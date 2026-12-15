/* Build both frequently opened solution-root layouts from the raw capture.
 * stdin: graph-data.json; stdout: a JSON object for graph.proof_layouts.
 */
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const local = path.join(__dirname, 'proof-layout.js');
const shared = fs.existsSync(local) ? local : path.join(__dirname, '../src/proof-layout.js');
const {projectProof, proofEdges, computeProofPositions, proofLayoutSignature} = require(shared);
const data = JSON.parse(fs.readFileSync(0, 'utf8'));
const children = new Map();
for (const node of data.nodes) {
  if (!children.has(node.parent)) children.set(node.parent, []);
  children.get(node.parent).push(node);
}
const root = data.nodes.find(n => n.id === 'solution');
if (!root || data.declarations.encoding === 'indices-v1') throw Error('Expected an unpacked solution graph');
const rows = [], stack = [root];
while (stack.length) {
  const n = stack.pop();
  rows.push(n);
  stack.push(...[...(children.get(n.id) || [])].reverse());
}
const layouts = {};
for (const depth of ['1', 'all']) {
  const graph = projectProof(rows, data.declarations, depth);
  computeProofPositions(graph.nodes, proofEdges(graph));
  const xy = graph.nodes.flatMap(n => [Math.round(n.x*10),Math.round(n.y*10)]);
  if (!xy.every(Number.isSafeInteger)) throw Error('Invalid proof layout coordinates');
  layouts['solution|'+depth] = {version:1, signature:proofLayoutSignature(graph), xy};
}
process.stdout.write(JSON.stringify(layouts));
