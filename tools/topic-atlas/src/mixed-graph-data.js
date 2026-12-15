// Front matter is still available in the reader. A numbered definition such
// as D003 "operator notation" is a mathematical item in the Challenge.
function isGraphTopic(topic) {
  if (!topic || !['challenge','solution'].includes(topic.scope)) return false;
  return topic.part !== 'Outline' && !/^(outline|notation)$/i.test(topic.title.trim());
}

// Test the source hierarchy, even when children are filtered out. Lean
// mappings and cross-document links do not give a heading children.
function isHeadingLeaf(node) {
  return node && node.kind!=='lean' && node.sourceKind!=='root' &&
    !children.get(node.id)?.some(id=>isGraphTopic(topics.get(id)));
}

function graphHeadingDepth(topic) {
  if (topic.kind === 'root') return 0;
  return PRESENTATION.nodes[topic.id]?.depth ?? ancestors(topic.id).length - 1;
}

/* Select the complete source branch first. A hidden descendant can still
 * supply a compiler route or a Lean mapping at the chosen display depth. */
function branchMembers(graph, branch) {
  const family = new Set(descendants(branch.id).map(n => n.id));
  const members = new Set(family);
  const parents = new Set(ancestors(branch.id).slice(0,-1).map(n=>n.id));
  for (const edge of graph.edges) {
    // Only a direct relationship to the selected family can bring a
    // passage from outside it into focus. Omit paths back up either book.
    if (edge.kind === 'hierarchy') continue;
    if (parents.has(edge.source) || parents.has(edge.target)) continue;
    if (family.size > 1 && edge.kind !== 'compiler route' && edge.kind !== 'mapping') continue;
    if (family.has(edge.source)) members.add(edge.target);
    if (family.has(edge.target)) members.add(edge.source);
  }
  return {family,members};
}

function representativeHeading(id, limit, branch) {
  if (topics.get(id).kind === 'root') return id;
  const path = ancestors(id).filter(n => n.kind !== 'root');
  const start = branch ? path.findIndex(n => n.id === branch.id) : -1;
  if (start >= 0) return path[Math.min(path.length, start + limit) - 1].id;
  // With a whole book selected its root stays at zero, just as in the overview.
  let last = path.length - 1;
  while (last > 0 && graphHeadingDepth(path[last]) > limit) last--;
  return path[last].id;
}

function projectHeadingGraph(graph) {
  if (state.graphBranch && !graph.nodes.some(n => n.id === state.graphBranch)) {
    return {...graph,nodes:[],edges:[],headingProjection:true,hiddenFocus:true};
  }
  const branch = topics.get(state.graphBranch);
  const limit = {parts:1, sections:2, subsections:3, subsubsections:4}[state.headingDetail];
  if (!branch && (!limit || !graph.nodes.some(n=>topics.has(n.id)))) return graph;

  const context = branch && branchMembers(graph, branch);
  const showPicks = !branch && $('#show-highlights').checked;
  const displayed = new Map(), highlighted = new Set();
  for (const node of graph.nodes) {
    if (context && !context.members.has(node.id)) continue;
    const local = !context || context.family.has(node.id);
    const keep = showPicks && readingHighlightPath.has(node.id);
    const id = local && limit && !keep && topics.has(node.id) ? representativeHeading(node.id, limit, branch) : node.id;
    displayed.set(node.id, id);
    if (node.challengeUse) highlighted.add(id);
  }

  const visible = new Set(displayed.values());
  const nodes = graph.nodes.filter(n => visible.has(n.id));
  for (const node of nodes) {
    if (highlighted.has(node.id)) node.challengeUse = true;
    if (node.kind === 'lean') {
      node.ownerIds = [...new Set(node.ownerIds.map(id => displayed.get(id)).filter(Boolean))];
    }
  }

  const links = new Map();
  for (const edge of graph.edges) {
    if (context && !context.family.has(edge.source) && !context.family.has(edge.target)) continue;
    const source = displayed.get(edge.source), target = displayed.get(edge.target);
    if (!source || !target || source === target) continue;
    const key = JSON.stringify([edge.kind, source, target]);
    let link = links.get(key);
    if (!link) {
      link = {...edge, source, target, route_count:0, evidence:[], sourceEdges:[]};
      if (edge.kind === 'mapping') {
        const heading = topics.get(source);
        link.tooltip = topicSection(heading) + ' · ' + networkTitle(heading) + '\n' + DATA.declarations[target].name;
      }
      links.set(key, link);
    }
    link.sourceEdges.push(edge);
    link.route_count += edge.route_count;
    link.evidence.push(...edge.evidence);
  }
  return {...graph, nodes, edges:[...links.values()],
    headingProjection:Boolean(branch)};
}

/* Build a projection from the frozen topic, mapping and compiler records. */
function buildMixedGraph(options) {
  const { solution = true, challenge = false, lean = false } = options;
  const nodes = new Map();
  const edges = [];
  const objects = new Map();
  const selected = topics.get(state.selected);
  const inChallengeView = state.mode === 'challenge' || selected?.scope === 'challenge';
  const subset = inChallengeView && !state.graphBranch ? challengeSelection() : null;
  const selectedChallenge = new Set();
  if (subset) {
    if (selected.scope === 'challenge') {
      for (const topic of descendants(selected.id)) selectedChallenge.add(topic.id);
    } else {
      for (const route of subset.routes) {
        for (const topic of ancestors(route.source)) selectedChallenge.add(topic.id);
      }
    }
  }

  for (const topic of DATA.nodes) {
    if (!isGraphTopic(topic)) continue;
    const isSolution = topic.scope === 'solution';
    const includeHeading = isSolution ? solution : challenge;
    const includeObjects = lean && (includeHeading || (!solution && !challenge));
    if (!includeHeading && !includeObjects) continue;

    const root = topic.kind === 'root';
    const sourceName = isSolution ? 'Solution' : 'Challenge';
    const title = root ? sourceName : networkTitle(topic);
    const challengeUse = root || (isSolution ? Boolean(subset?.expanded.has(topic.id)) : selectedChallenge.has(topic.id));
    if (includeHeading) {
      const part = PRESENTATION.nodes[topic.id]?.part || null;
      nodes.set(topic.id, {
        id: topic.id, kind: topic.scope, sourceKind: topic.kind, title,
        number: root ? '' : topic.number, depth: graphHeadingDepth(topic), parent: topic.parent,
        part, cluster: root ? topic.id : part || topic.part,
        document: topic.document, line: topic.line, challengeUse,
        tooltip: root ? title : sourceName + ' ' + topic.number + ' · ' + title
      });
    }
    if (!includeObjects) continue;

    for (const endpoint of topic.endpoints || []) {
      const id = endpoint.profile + ':' + endpoint.declaration;
      const declaration = DATA.declarations[id];
      if (!declaration) continue;
      if (!objects.has(id)) {
        const constant = SEMANTIC.constants[SEMANTIC.raw_to_canonical[id]];
        const item = {
          id, kind: 'lean', sourceKind: constant?.kind || endpoint.kind || 'declaration',
          title: declaration.name, number: declaration.name, depth: 0, part: null,
          profile: declaration.profile, module: declaration.module, ownerIds: [], challengeUse: false,
          tooltip: declaration.name + '\n' + declaration.module + ' · ' + declaration.profile
        };
        objects.set(id, item);
        nodes.set(id, item);
      }
      objects.get(id).ownerIds.push(topic.id);
      if (challengeUse) objects.get(id).challengeUse = true;
      if (!includeHeading) continue;

      const reviewTopic = isSolution ? canonicalTopic(topic.id) : topic.id;
      const evidence = {
        ...endpoint, source: topic.id, target: id, document: topic.document, headingLine: topic.line,
        auditId: topic.audit_id || null, reviewTopic
      };
      edges.push({
        source: topic.id, target: id, kind: 'mapping', route_count: 1,
        tooltip: sourceName + ' ' + topic.number + ' · ' + title + '\n' + declaration.name,
        evidence: [evidence]
      });
    }
  }

  // The same-part and cross-part solution evidence already records direct witnesses.
  SEMANTIC.edges.forEach((edge, index) => {
    if (edge.kind === 'hierarchy') return;
    if (!nodes.has(edge.source) || !nodes.has(edge.target) || !relationEnabled(edge.kind)) return;
    edges.push({ ...edge, index, tooltip: RELATION_LABELS[edge.kind] });
  });
  const crossDocument = new Map();
  for (const edge of DATA.edges) {
    if (!nodes.has(edge.source) || !nodes.has(edge.target)) continue;
    // Source containment includes the document roots.
    if (edge.kind === 'contains') {
      if (state.supportLayers.hierarchy) {
        edges.push({ ...edge, kind: 'hierarchy', route_count: 1, evidence: [edge], tooltip: RELATION_LABELS.hierarchy });
      }
    } else if (edge.kind === 'compiler route' && state.supportLayers.cross !== false) {
      const pair = JSON.stringify([edge.source, edge.target]);
      if (!crossDocument.has(pair)) {
        crossDocument.set(pair, {
          source: edge.source, target: edge.target, kind: edge.kind, evidence: [],
          route_count: 0, tooltip: 'Challenge passage and supporting solution topic'
        });
      }
      const combined = crossDocument.get(pair);
      combined.evidence.push(edge);
      combined.route_count += 1;
    }
  }
  edges.push(...crossDocument.values());

  for (const object of objects.values()) {
    const declaration = DATA.declarations[object.id];
    const body = new Set(declaration.value_deps);
    const type = new Set(declaration.type_deps);
    for (const target of declaration.deps) {
      if (!objects.has(target)) continue;
      const showBody = body.has(target) && state.supportLayers.proof;
      const showType = type.has(target) && state.supportLayers.definitions;
      if (!showBody && !showType) continue;
      edges.push({
        source: object.id, target, kind: showBody ? 'lean-body' : 'lean-type',
        route_count: 1, tooltip: 'Direct Lean ' + (showBody ? 'body' : 'type') + ' dependency',
        evidence: [{ profile: declaration.profile, inBody: body.has(target), inType: type.has(target) }]
      });
    }
  }
  return projectHeadingGraph({ nodes: [...nodes.values()], edges, subset });
}
