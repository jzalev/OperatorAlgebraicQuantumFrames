/* Compiler identifiers occur in many adjacency lists. Decode references once,
   reusing the same string objects across the declaration table. */
function readBrowserGraph(source) {
  const graph = JSON.parse(source);
  const table = graph.declarations;
  if (table.encoding !== 'indices-v1') return graph;
  const names = table.rows.map(row => row[0]);
  const lookUp = index => names[index];
  const declarations = Object.create(null);
  for (const [id, moduleIndex, deps, typeDeps, valueDeps, extra] of table.rows) {
    const separator = id.indexOf(':');
    declarations[id] = {
      ...extra,
      id,
      profile: id.slice(0, separator),
      name: id.slice(separator + 1),
      module: table.modules[moduleIndex],
      deps: deps.map(lookUp),
      type_deps: typeDeps.map(lookUp),
      value_deps: valueDeps.map(lookUp)
    };
  }
  graph.declarations = declarations;
  return graph;
}

function readBrowserSemantic(source, declarations) {
  const semantic = JSON.parse(source);
  const table = semantic.constants;
  if (table.encoding !== 'indices-v1') return semantic;
  const names = Object.keys(declarations);
  const constants = Object.create(null);
  const canonicalIds = Object.create(null);
  for (const [key, members, digest, extra] of table.rows) {
    const rawIds = members.map(index => names[index]);
    const first = declarations[rawIds[0]];
    constants[key] = {name:first.name, module:first.module, ...extra,
                      raw_ids:rawIds, source_sha256:table.hashes[digest]};
    for (const id of rawIds) canonicalIds[id] = key;
  }
  semantic.constants = constants;
  semantic.raw_to_canonical = canonicalIds;
  return semantic;
}
