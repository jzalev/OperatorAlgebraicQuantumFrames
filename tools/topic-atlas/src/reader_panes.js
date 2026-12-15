/* Dockview Core 8.6.0 splitview, vendored from the Docker workbench. */
function mountReaderPanes({host, graph, reader, onResize}) {
  const dv = window['dockview-core'];
  if (!dv?.createSplitview) throw new Error('Missing the local Dockview Core pane engine');
  const fromEnd = {HORIZONTAL: 2 / 3, VERTICAL: 0.70};
  let api, graphPanel, surface, sash, observer, frame = 0, open = false;
  let measuredWidth = 0, measuredHeight = 0;

  class ContentPanel extends dv.SplitviewPanel {
    getComponent() {
      this.element.append(this.id === 'graph' ? graph : reader);
      return {update() {}, dispose() {}};
    }
    // An atlas selection should keep focus when Dockview adds the other pane.
    focus() {}
  }

  function layoutMetrics() {
    const horizontal = api.orientation === dv.Orientation.HORIZONTAL;
    const total = horizontal ? host.clientWidth : host.clientHeight;
    return {
      horizontal,
      total,
      graphSize: horizontal ? graphPanel.width : graphPanel.height,
      minGraph: horizontal ? 320 : Math.min(182, Math.floor(total / 3)),
      minReader: horizontal ? 250 : Math.min(130, Math.floor(total / 3))
    };
  }

  function updateSeparator() {
    if (!api || !graphPanel || !sash) return;
    const m = layoutMetrics();
    const percent = n => String(Math.round(100 * n / Math.max(1,m.total)));
    sash.setAttribute('aria-orientation', m.horizontal ? 'vertical' : 'horizontal');
    sash.setAttribute('aria-valuemin', percent(m.minGraph));
    sash.setAttribute('aria-valuemax', percent(m.total - m.minReader));
    sash.setAttribute('aria-valuenow', percent(m.graphSize));
    sash.setAttribute('aria-valuetext', percent(m.graphSize) + '% graph');
  }

  function emitResize() {
    if (frame) return;
    frame = requestAnimationFrame(() => {
      frame = 0;
      updateSeparator();
      onResize?.();
    });
  }

  function resizeFromKey(event) {
    const m = layoutMetrics();
    const step = event.shiftKey ? 80 : 24;
    const changes = m.horizontal ? {ArrowLeft:-step, ArrowRight:step}
                                  : {ArrowUp:-step, ArrowDown:step};
    let target = m.graphSize + changes[event.key];
    if (event.key === 'Home') target = m.minGraph;
    if (event.key === 'End') target = m.total - m.minReader;
    if (!Number.isFinite(target)) return;
    event.preventDefault();
    event.stopPropagation();
    graphPanel.api.setSize({size: Math.max(m.minGraph, Math.min(m.total - m.minReader, target))});
    updateSeparator();
    emitResize();
  }

  function unmount() {
    if (!api) return;
    const m = layoutMetrics();
    const oldTotal = m.horizontal ? measuredWidth : measuredHeight;
    if (oldTotal) fromEnd[api.orientation] = Math.min(0.8,Math.max(0.2,1 - m.graphSize / oldTotal));
    sash.removeEventListener('keydown', resizeFromKey);
    host.append(graph, reader);
    api.dispose();
    surface.remove();
    api = graphPanel = surface = sash = null;
    host.classList.remove('reader-split', 'reader-stacked');
  }

  function layout() {
    if (!open) return;
    const width = host.clientWidth, height = host.clientHeight;
    if (!width || !height) return;
    const sideBySide = width >= 900 || (width >= 760 && width >= 1.2 * height);
    const axis = sideBySide ? dv.Orientation.HORIZONTAL : dv.Orientation.VERTICAL;
    if (api && axis !== api.orientation) unmount();
    if (api && measuredWidth === width && measuredHeight === height) return;
    measuredWidth = width;
    measuredHeight = height;
    if (api) {
      api.layout(width, height);
      emitResize();
      return;
    }
    host.classList.add('reader-split');
    surface = document.createElement('div');
    surface.className = 'reader-split-surface';
    host.append(surface);
    api = dv.createSplitview(surface, {
      orientation: axis,
      proportionalLayout: true,
      disableAutoResizing: true,
      createComponent: ({id,name}) => new ContentPanel(id,name)
    });
    api.layout(width, height);
    const horizontal = axis === dv.Orientation.HORIZONTAL;
    host.classList.toggle('reader-stacked', !horizontal);
    const size = horizontal ? width : height;
    graphPanel = api.addPanel({
      id:'graph', component:'atlas-graph', size,
      minimumSize:horizontal ? 320 : Math.min(182, Math.floor(size/3))
    });
    api.addPanel({
      id:'reader', component:'atlas-document', size:Math.round(size * fromEnd[axis]),
      minimumSize:horizontal ? 250 : Math.min(130, Math.floor(size/3))
    });
    sash = surface.querySelector('.dv-sash');
    sash.setAttribute('role','separator');
    sash.setAttribute('aria-label','Resize graph and Markdown reader');
    sash.setAttribute('aria-controls', graph.id + ' ' + reader.id);
    sash.tabIndex = 0;
    sash.addEventListener('keydown', resizeFromKey);
    api.onDidLayoutChange(emitResize);
    updateSeparator();
    emitResize();
  }

  observer = new ResizeObserver(layout);
  observer.observe(host);
  return {
    setOpen(next) {
      open = Boolean(next);
      if (open) layout();
      else if (api) { unmount(); emitResize(); }
    },
    dispose() {
      observer.disconnect();
      open = false;
      unmount();
      cancelAnimationFrame(frame);
    }
  };
}
window.mountReaderPanes = mountReaderPanes;
