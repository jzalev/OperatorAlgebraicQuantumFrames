/* Transparent 240 × 180 illustrations. Coordinates describe the drawings,
 * not measured quantities or extra links in the Lean dependency graph.
 * Each foreground and accent ink is supplied by the surrounding atlas. */
function constellationArt(motif, ink, accent) {
  const out = [];
  const pi = Math.PI, rad = pi/180;
  const q = v => Math.round(v * 10) / 10;
  const xy = (x,y) => q(x)+' '+q(y);
  const point = (x,y,r,a) => xy(x + r*Math.cos(a), y + r*Math.sin(a));
  const group = (transform, draw) => {
    out.push('<g transform="'+transform+'">');
    draw();
    out.push('</g>');
  };
  function line(d, colour=ink, width=2.2, opacity=1, dash='') {
    out.push('<path d="'+d+'" stroke="'+colour+'" stroke-width="'+width+'" opacity="'+opacity+'"'+
      (dash ? ' stroke-dasharray="'+dash+'"' : '')+'/>');
  }
  function wash(d, colour=ink, opacity=.13) {
    out.push('<path d="'+d+'" fill="'+colour+'" opacity="'+opacity+'"/>');
  }
  function oval(x,y,rx,ry,angle=0,colour=ink,width=1.6,opacity=1) {
    out.push('<ellipse cx="'+q(x)+'" cy="'+q(y)+'" rx="'+q(rx)+'" ry="'+q(ry)+
      '" stroke="'+colour+'" stroke-width="'+width+'" opacity="'+opacity+'"'+
      (angle ? ' transform="rotate('+angle+' '+q(x)+' '+q(y)+')"' : '')+'/>');
  }
  function glint(x,y,r=6,colour=accent) {
    const u = r*.2;
    wash('M'+xy(x,y-r)+'Q'+xy(x+u,y-u)+' '+xy(x+r,y)+'Q'+xy(x+u,y+u)+' '+xy(x,y+r)+
      'Q'+xy(x-u,y+u)+' '+xy(x-r,y)+'Q'+xy(x-u,y-u)+' '+xy(x,y-r)+'Z', colour,1);
  }
  function bead(x,y,r=4,colour=accent) {
    oval(x,y,r,r,0,colour,1.9);
    if (r>=4) glint(x,y,r*.78,colour);
  }
  function head(x,y,angle,colour=ink,size=1) {
    group('translate('+xy(x,y)+') rotate('+q(angle)+') scale('+size+')',
      () => wash('M1 0L-12 -4.6 -9 0 -12 4.6Z',colour,1));
  }
  // Interpolate the two edges of a ribbon of one or more cubic segments.
  function bundle(a,b,n,colour=ink,width=2,opacity=1) {
    const rail = t => {
      const values = a.map((v,i) => q(v+(b[i]-v)*t));
      return 'M'+values[0]+' '+values[1]+'C'+values.slice(2).join(' ');
    };
    let d='';
    for(let i=1;i<n-1;i++) d+=rail(i/(n-1));
    if(d) line(d,colour,q(width*.69),opacity*.85);
    line(rail(0)+rail(1),colour,width,opacity);
  }
  // A shell is made of meridians and bowed parallels, all bounded by the rim.
  function shell(x,y,r,angle,colour=ink) {
    const n = r>30 ? 5 : r>20 ? 4 : 3;
    let d='';
    for(let i=1-n;i<n;i++) {
      const t = Math.sin(i*pi/(2*n));
      const offset = r*t, span = Math.sqrt(r*r-offset*offset);
      d+='M'+xy(0,-r)+'C'+xy(1.32*offset,-r*.64)+' '+xy(1.32*offset,r*.64)+' '+xy(0,r);
      d+='M'+xy(-span,offset)+'Q'+xy(0,offset+span*span*.47/r)+' '+xy(span,offset);
    }
    group('translate('+xy(x,y)+') rotate('+angle+')',()=>{
      line(d,colour,r<23?1.1:1.35,.86);
      oval(0,0,r,r,0,colour,2.25);
      line('M'+xy(-r,0)+'A'+xy(r,r)+' 0 0 0 '+xy(0,r),colour,3.3);
    });
  }
  // Oblique grid whose half-axes are u and v.
  function lattice(x,y,ux,uy,vx,vy,n=8,colour=ink) {
    const p=(a,b)=>xy(x+a*ux+b*vx,y+a*uy+b*vy);
    let d='';
    for(let i=1;i<n;i++) {
      const t=2*i/n-1;
      d+='M'+p(t,-1)+'L'+p(t,1)+'M'+p(-1,t)+'L'+p(1,t);
    }
    line(d,colour,1.35,.82);
    line('M'+p(-1,-1)+'L'+p(1,-1)+' '+p(1,1)+' '+p(-1,1)+'Z',colour,2);
    return p;
  }
  // Successive tangents make a logarithmically tightening spiral.
  function eddy(x,y,r,start,sign=1,colour=accent) {
    const a=start*rad, da=sign*pi/5;
    let d='M'+point(x,y,r,a);
    for(let i=1;i<=19;i++) {
      const theta=a+i*da;
      const s=r*Math.pow(.887,i);
      d+='Q'+point(x,y,s*1.115,theta-da/2)+' '+point(x,y,s,theta);
    }
    line(d,colour,2.7);
    line('M'+point(x,y,r,a+.42*sign)+'A'+xy(r,r)+' 0 0 '+(sign>0?1:0)+' '+
      point(x,y,r,a+2.5*sign),colour,1.45,.88);
  }
  function ground() {
    return lattice(120,123,57,22,-49,24,8);
  }
  function axes() {
    line('M112 113L209 144M112 113L38 149M112 113V20',ink,2.8);
    head(214,146,18);head(32,152,154);head(112,15,-90);
    line('M112 96L128 101V118M101 118V101L112 96',accent,2.2);
  }
  switch(motif) {
    case 'frame':
      // Several finite windows meet the same bundle of continuations.
      oval(87,87,83,56,-47,accent,1.3,.72);
      bundle([107,71,151,96,164,47,224,58],
        [104,109,142,82,175,135,225,116],8,ink,2.4);
      line('M130 39C151 41 143 78 172 83S214 95 231 91M137 139C164 130 148 95 180 88',accent,2.7);
      shell(67,90,42,-18);
      shell(108,38,21,22,accent);
      shell(116,140,21,-16);
      shell(35,139,13,36,accent);
      bead(179,88,5.5); glint(217,37,8);
      break;
    case 'flow':
      // Bundle separating into through-flow and counter-winding defects.
      bundle([12,87,74,88,65,25,128,25,167,25,185,65,221,34],
        [12,99,69,102,79,76,109,79,152,83,160,157,226,138],7,ink,2.65);
      line('M14 74C66 74 66 14 131 14M12 108C62 103 65 135 111 135',accent,2.5);
      eddy(131,40,26,-90,1);
      eddy(111,111,24,90,-1);
      line('M12 116C60 115 75 156 130 156S161 103 194 103',ink,2.3);
      eddy(194,79,24,90,-1,ink);
      head(224,31,-41,ink);head(230,137,-18);glint(47,47,6);glint(154,138,6);
      break;
    case 'events':
      ground();
      bundle([25,52,63,53,86,77,120,123],
        [65,26,81,62,93,69,120,123],4,accent,2.4);
      bundle([181,25,161,65,133,74,120,123],
        [217,61,162,61,153,113,120,123],4,ink,2.4);
      shell(119,39,23,17);
      line('M119 63L120 113',ink,2.2,.9,'4 5');
      for(const [x,y] of [[25,52],[65,26],[181,25],[217,61]]) bead(x,y,5);
      oval(120,123,34,14,0,accent,2.1);oval(120,123,19,8,0,accent);
      glint(120,123,15);
      break;
    case 'split':
      // One channel with exactly four output branches.
      shell(39,90,28,-22);
      bundle([64,79,89,84,90,85,109,90],
        [64,101,89,96,90,95,109,90],5,ink);
      line('M159 24Q236 90 159 156',accent,1.6,.8,'2 6');
      for(const s of [-1,1]) {
        bundle([93,90,124,90,107,90+s*65,139,90+s*65],
          [99,90,131,90,119,90+s*55,141,90+s*55],4,s===1?ink:accent,2.3);
        bundle([108,90,140,90,145,90+s*27,180,90+s*27],
          [108,90,140,90,150,90+s*17,180,90+s*17],3,s===1?accent:ink,2.6);
        shell(159,90+s*60,19,s*20,s===1?ink:accent);
        shell(199,90+s*22,19,-s*20,s===1?accent:ink);
      }
      glint(102,90,10);
      break;
    case 'curvature': {
      // A projected regular net dips into a narrow throat.
      const p=(i,j)=>{
        const h=Math.hypot(i,j);
        const fall=100/(1+Math.pow(h/1.62,3.2));
        return xy(120+(i-j)*8.8,60+(i+j)*4.1+fall);
      };
      let d='', rim='';
      for(let i=-6;i<=6;i++) for(let axis=0;axis<2;axis++) {
        let r='';
        for(let j=-12;j<=12;j++) r+=(j===-12?'M':'L')+(axis?p(i,j/2):p(j/2,i));
        if(Math.abs(i)===6) rim+=r;
        else d+=r;
      }
      line(d,ink,1.55,.86);line(rim,ink,2.7);
      for (const [y,r] of [[85,22],[95,18],[106,15],[117,13],[128,11],[139,9],[148,7],[155,5]])
        oval(120,y,r,r*.36,0,accent,1.55,.86);
      line('M34 63C81 79 97 72 104 110S111 160 120 160C136 160 128 98 146 83S183 66 211 49',accent,3);
      glint(103,105,8); bead(184,61,5);
      break;
    }
    case 'pushforward':
      ground();
      bundle([16,49,67,41,64,94,92,112],
        [85,21,120,43,66,85,92,112],6,ink,2.5);
      bundle([134,22,183,52,111,87,148,134],
        [221,52,198,78,132,83,148,134],7,accent,2.5);
      line('M15 50Q118 -19 224 52',ink,2);
      for(const [x,y] of [[16,49],[47,32],[85,21],[134,22],[173,29],[221,52]]) bead(x,y,5);
      head(92,112,49,ink,1.25);head(148,134,54,accent,1.25);
      oval(92,112,17,7,0,ink,2.4);oval(148,134,17,7,0,accent,2.4);
      glint(92,112,9,ink);glint(148,134,9,accent);
      break;
    case 'sectors':
      // Peel apart the sectors of two orthogonal cuts.
      group('translate(120 90) rotate(-18)',()=>{
        line('M-112 0H112M0 -78V78',ink,1.5,.84,'4 6');
        for(const u of [-1,1]) for(const v of [-1,1]) {
          group('scale('+u+' '+v+') translate(8 7)',()=>{
            const c=u===v?ink:accent;
            const wedge='M0 0H87A87 56 0 0 1 0 56Z';
            wash(wedge,c,.16);
            line(wedge,c,3);
            let d='';
            for(let i=1;i<=5;i++) d+='M'+xy(14.5*i,0)+'A'+xy(14.5*i,9.33*i)+' 0 0 1 '+xy(0,9.33*i);
            for(let i=1;i<=5;i++) d+='M0 0L'+xy(87*Math.cos(i*pi/12),56*Math.sin(i*pi/12));
            line(d,c,1.25,.77);
          });
        }
        bead(0,0,5);
      });
      break;
    case 'entangled':
      oval(119,90,111,35,19,accent,1.5,.83);
      bundle([46,29,130,-5,110,170,199,142],
        [66,43,116,32,132,139,171,141],6,accent,2.4);
      bundle([40,94,78,150,158,18,206,85],
        [66,89,109,106,126,47,174,88],6,ink,2.5);
      shell(47,63,33,-29);
      shell(192,116,33,28,accent);
      line('M66 118C102 126 146 41 187 59',ink,1.7,.95,'2 6');
      glint(120,89,12);glint(88,132,7);glint(161,42,7,ink);
      break;
    case 'basis':
      lattice(112,113,51,16,-42,21,6,accent);
      axes();
      line('M164 130V63L112 46 71 67V134M164 63L122 84 71 67M122 84V150',ink,1.7,.84,'4 4');
      bead(112,113,5);glint(164,63,8);
      break;
    case 'matrix':
    case 'trace':
    case 'density': {
      const tr=motif==='trace', rho=motif==='density';
      const count=6, size=20;
      // Bracketed array. Trace picks out precisely the diagonal.
      line('M53 19H39V161H53M187 19H201V161H187',ink,3.6);
      lattice(120,90,60,0,0,60,count,ink);
      let main='',other='';
      for(let i=0;i<count;i++) for(let j=0;j<count;j++) {
        const x=60+size*i,y=30+size*j,sep=Math.abs(i-j);
        const tile='M'+xy(x+1,y+1)+'h18v18h-18Z';
        if(i===j) main+=tile;
        else if(rho && sep<=2) wash(tile,ink,.67/sep);
        else if(!tr && !rho && (i+j*2)%4<2) other+=tile;
      }
      if(other) wash(other,ink,.41);
      wash(main,accent,.85);
      if(tr) {
        line('M53 23L187 157',accent,3);head(190,160,45,accent);
      } else if(rho) {
        oval(120,90,101,30,43,accent,2.1);
        glint(77,53,11);
      }
      break;
    }
    case 'projection':
      ground();
      line('M73 143L162 37M73 143L162 128',ink,3.4);
      line('M162 37V128M149 130V117L162 115',accent,2.1,.95,'4 4');
      head(162,37,-50);head(162,128,-10);
      bead(73,143,5);bead(162,37,8);bead(162,128,6);
      oval(162,128,23,9,-10,accent,2);
      break;
    case 'tensor':
      lattice(143,84,48,15,-33,18,5,accent);
      lattice(143,124,48,15,-33,18,5);
      line('M61 87V133M52 99H71M43 66L138 15M43 66L17 57M43 66V31',ink,2.8);
      head(138,15,-28);head(17,57,-161);head(43,31,-90);
      line('M62 87L62 127M128 51V91M158 117V157M224 81V121',ink,2.3);
      line('M96 18L112 34M96 34L112 18',accent,3);
      break;
    case 'channel':
      bundle([14,41,85,41,75,74,121,74,170,74,161,49,227,49],
        [14,139,85,139,75,106,121,106,170,106,161,131,227,131],10);
      for(const i of [-1,0,1]) oval(120+i*14,90,12,57+9*Math.abs(i),-7,accent,2.3);
      head(229,49,-4);head(229,131,4);
      break;
    case 'rotation':
      shell(118,90,53,-21);
      line('M88 10L148 170',accent,2.4);
      line('M189 38C226 47 210 83 157 111S43 151 32 130C21 109 39 93 65 78',accent,3.2);
      head(68,76,-31,accent,1.3);head(88,10,-111,accent);
      break;
    case 'commutator':
      // Two orders, separated at the far ends to show their comparison.
      lattice(117,91,58,28,33,-38,5,ink);
      line('M26 101L93 24 206 66M26 101L142 157 217 94',ink,3.3);
      head(93,24,-49);head(206,66,20);head(142,157,26);head(217,94,-40);
      line('M206 66L217 94',accent,3.5);
      oval(211,80,16,23,-21,accent,2);
      bead(26,101,7);glint(212,80,7);
      break;
    case 'loop':
      lattice(119,91,62,35,43,-42,7);
      line('M49 96L107 40 190 86 132 143Z',accent,3.6);
      for(const [x,y,a] of [[107,40,-44],[190,86,30],[132,143,136],[49,96,-150]])
        head(x,y,a,accent,1.28);
      glint(119,92,10);
      break;
    case 'tree':
      // A refinement of each of four branches, with no botanical imagery.
      for(let i=0;i<4;i++) {
        const x=36+56*i,y=81-6*(i===1||i===2);
        const c=i%2?ink:accent;
        line('M120 27C120 52 '+xy(x,41)+' '+xy(x,y),c,3.2);
        for(const j of [-21,-7,7,21]) {
          const h=144+9*(Math.abs(j)===7);
          line('M'+xy(x,y)+'C'+xy(x,112)+' '+xy(x+j,118)+' '+xy(x+j,h),c,1.9);
          bead(x+j,h,3.5,c);
        }
        bead(x,y,6,c);
      }
      shell(120,24,15,-15);
      break;
    case 'probability':
      line('M17 143H222M30 153V22',ink,2.8);
      head(222,143,0);head(30,21,-90);
      line('M30 134C64 134 46 43 78 43S100 122 131 103S163 39 203 132',ink,2.4);
      for(const [x,h] of [[46,112],[62,67],[78,43],[94,64],[110,102],[126,105],[142,92],[158,74],[174,76],[190,104]]) {
        line('M'+xy(x,143)+'V'+h,accent,3);
        bead(x,h,4);
      }
      break;
    case 'spectrum':
      line('M21 119H220M38 56L203 32',ink,2.2);
      head(220,119,0);
      for(const [i,x] of [37,56,82,97,157,178,204].entries()) {
        const u=120+(x-120)*.73,y=50-(u-80)*.15;
        line('M'+xy(u,y)+'L'+xy(x,119),i<4?ink:accent,2.4);
        bead(x,119,5);
      }
      line('M37 135V145H97V135M157 135V145H204V135',accent,2.6);
      break;
    case 'defect':
      bundle([12,30,87,20,84,132,157,149,190,158,218,127,228,89],
        [12,76,53,70,65,165,157,163,203,163,223,134,228,116],5,ink,2.25);
      line('M10 94C50 91 60 151 92 158M28 15C106 12 80 137 160 137',accent,2.5);
      eddy(160,81,56,90,-1,accent);
      eddy(52,135,24,-90,1,ink);
      glint(160,81,9);
      break;
    case 'dual':
      lattice(76,90,19,-57,-37,-15,6);
      lattice(164,90,19,-57,-37,-15,6,accent);
      line('M43 127L130 52M110 53L197 127',ink,2.8);
      for(const [x,y] of [[43,127],[130,52],[110,53],[197,127]]) bead(x,y,5);
      glint(120,90,10);
      break;
    case 'propagation':
      bundle([12,119,69,119,93,22,217,22],
        [19,157,83,157,139,68,223,68],7);
      for(const [x,y,r] of [[44,127,17],[116,83,23],[185,48,28]]) shell(x,y,r,24,accent);
      head(223,22,0);head(229,68,0);
      break;
    case 'metric':
      lattice(118,89,64,22,-37,39,9);
      line('M41 93Q91 2 186 72M41 93L186 72M41 93Q144 170 186 72',accent,2.8);
      for(const x of [66,91,116,141,166]){
        const y=93-(x-41)*21/145;
        line('M'+xy(x-1,y-6)+'l2 12',accent,2);
      }
      bead(41,93,6);bead(186,72,6);
      break;
    case 'symmetry':
      oval(120,90,70,70,0,ink,1.7);
      for(let i=0;i<6;i++) {
        group('rotate('+(60*i)+' 120 90)',()=>{
          line('M120 90Q63 55 120 20Q162 42 120 90',i%2?ink:accent,2.4);
          bead(120,20,5,i%2?accent:ink);
        });
      }
      glint(120,90,13);
      break;
    case 'algebra':
      for(const [i,dx] of [-47,0,47].entries()) {
        lattice(120+dx,90-dx*.32,34,11,-7,55,5,i===1?accent:ink);
      }
      line('M39 96H201',accent,3);
      head(201,96,0,accent);
      break;
    case 'index':
      line('M31 145H217M40 154V21',ink,2.4);
      head(217,145,0);head(40,21,-90);
      for(let i=0;i<7;i++){
        let d='';
        for(let j=0;j<=i;j++){
          const x=59+j*22,y=128-(i-j)*16;
          bead(x,y,3.7,i%2?ink:accent);
          d+=(j?'L':'M')+xy(x,y);
        }
        if(i) line(d,i%2?ink:accent,1.5,.74);
      }
      break;
    case 'sum':
      for(const i of [-1,1]) {
        const c=i===1?accent:ink;
        lattice(120+59*i,90,38,14,-8,42,5,c);
      }
      oval(120,90,16,16,0,ink,2.3);
      line('M120 74V106M104 90H136',ink,2.8);
      break;
    case 'cone':
      for(const s of [1,-1]) {
        const c=s===1?ink:accent;
        let d='';
        for(let i=0;i<=12;i++) d+='M120 90L'+xy(120+70*Math.cos(i*pi/12),90+s*(62+15*Math.sin(i*pi/12)));
        line(d,c,1.55);
        for(const t of [.35,.66,1]) oval(120,90+s*62*t,70*t,15*t,0,c,2);
      }
      line('M21 109L222 71',ink,1.8,.87,'3 5');glint(120,90,12);
      break;
    case 'braid':
      for(const s of [1,-1]) {
        bundle([13,90+s*30,64,90+s*30,63,90-s*62,117,90-s*62,169,90-s*62,172,90+s*30,228,90+s*30],
          [13,90+s*55,64,90+s*55,63,90-s*37,117,90-s*37,169,90-s*37,172,90+s*55,228,90+s*55],6,s===1?ink:accent,2.5);
      }
      bead(64,90,8);bead(173,90,8,ink);
      break;
    default:
      shell(120,90,60,-15);
  }
  return '<g fill="none" stroke-linecap="round" stroke-linejoin="round">'+out.join('')+'</g>';
}
