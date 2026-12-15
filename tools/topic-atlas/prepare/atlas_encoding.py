"""Encode compiler edges by declaration index for the browser snapshot."""
def compact_browser_graph(data):
    declarations = data["declarations"]
    indices = {key: index for index, key in enumerate(declarations)}
    modules = {}
    rows = []
    fields = {"id", "name", "module", "profile", "deps", "type_deps", "value_deps"}
    for key, declaration in declarations.items():
        if declaration["id"] != key or key != declaration["profile"] + ":" + declaration["name"]:
            raise ValueError(f"Declaration identity mismatch for {key}")
        module = declaration["module"]
        module_index = modules.setdefault(module, len(modules))
        links = [[indices[name] for name in declaration[field]]
                 for field in ("deps", "type_deps", "value_deps")]
        extra = {k: v for k, v in declaration.items() if k not in fields}
        rows.append([key, module_index, *links, extra])
    return {**data, "declarations": {"encoding": "indices-v1", "modules": list(modules), "rows": rows}}


def compact_browser_semantic(semantic, data):
    """Store the mapping once. The reader can traverse it in either direction."""
    declarations = data["declarations"]
    indices = {key: i for i, key in enumerate(declarations)}
    hashes, rows, raw_map = {}, [], {}
    shared_fields = {"raw_ids", "source_sha256", "name", "module"}
    for key, constant in semantic["constants"].items():
        names = constant["raw_ids"]
        first = declarations[names[0]]
        extra = {k: v for k, v in constant.items() if k not in shared_fields}
        for field in ("name", "module"):
            if constant[field] != first[field]:
                extra[field] = constant[field]
        digest = constant["source_sha256"]
        rows.append([key, [indices[n] for n in names], hashes.setdefault(digest, len(hashes)), extra])
        raw_map.update((n, key) for n in names)
    if raw_map != semantic["raw_to_canonical"]:
        raise ValueError("The two compiler identity mappings disagree")
    result = {k: v for k, v in semantic.items() if k != "raw_to_canonical"}
    result["constants"] = {"encoding": "indices-v1", "hashes": list(hashes), "rows": rows}
    return result
