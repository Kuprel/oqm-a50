#!/usr/bin/env python3
"""Generate standalone vector circuit diagrams from the exact OpenQASM schedules."""
from xml.etree import ElementTree as ET
from check import CASES, ROOT, read_qasm, lean_data, require, verify

NS = "http://www.w3.org/2000/svg"
ET.register_namespace("", NS)
INK = "#112944"
SUB = "#415a73"
TEAL = "#00756e"
BLUE = "#274eaa"
ORANGE = "#9b460e"
WHITE = "#ffffff"


def lanes(pairs):
    """Interval coloring. Separate columns avoid line overlap within a matching."""
    ends, placed = [], []
    for c, t in sorted(pairs, key=lambda p: min(p)):
        lo, hi = sorted((c, t))
        idx = next((i for i, y in enumerate(ends) if y < lo), len(ends))
        if idx == len(ends):
            ends.append(hi)
        else:
            ends[idx] = hi
        placed.append((c, t, idx))
    return placed, len(ends)


def draw(case):
    name, cost, widths = case
    verify(*case)
    depth = len(widths)
    path = ROOT / "circuits" / f"golay_{cost}cx_d{depth}.qasm"
    plus, stages = read_qasm(path)
    require((plus, stages) == lean_data(name), "literal data mismatch")
    w, h = 1520, 1216
    root = ET.Element("svg", {"xmlns": NS, "width":str(w), "height":str(h),
        "viewBox":f"0 0 {w} {h}", "role":"img", "aria-labelledby":"title desc"})

    def el(parent, tag, **attrs):
        return ET.SubElement(parent, tag, {k.replace('_', '-'):str(v) for k,v in attrs.items()})

    def label(x,y,txt,size=18,fill=INK,bold=500,anchor="start",mono=False,p=root,ls=0):
        family = "Menlo, Consolas, monospace" if mono else "Helvetica Neue, Arial, sans-serif"
        el(p,"text",x=x,y=y,font_family=family,font_size=size,font_weight=bold,
           fill=fill,text_anchor=anchor,letter_spacing=ls).text = txt

    def line(x1,y1,x2,y2,color,sw=1,p=root):
        el(p,"line",x1=x1,y1=y1,x2=x2,y2=y2,stroke=color,stroke_width=sw)

    def rect(x,y,width,height,color,r=0,p=root,**extra):
        return el(p,"rect",x=x,y=y,width=width,height=height,fill=color,rx=r,**extra)

    def target(x,y,color,p=root):
        el(p,"circle",cx=x,cy=y,r=10,fill=WHITE,stroke=color,stroke_width=2.8)
        line(x-9,y,x+9,y,color,2.5,p)
        line(x,y-9,x,y+9,color,2.5,p)

    def dot(x,y,color,p=root):
        el(p,"circle",cx=x,cy=y,r=6.9,fill=color,stroke=WHITE,stroke_width=1.4)

    def had(x,y,p=root):
        rect(x-13,y-13,26,26,"#ffeed7",5,p,stroke="#c06b20",stroke_width=1.5)
        label(x,y+6,"H",17,ORANGE,700,"middle",p=p)

    el(root,"title",id="title").text = f"Quantum Golay logical zero with {cost} CNOTs in {depth} layers"
    el(root,"desc",id="desc").text = (
        "Read the wires from top to bottom in cyclic order. Each begins at zero. "
        f"Apply Hadamards on {', '.join(map(str, sorted(plus)))}. " +
        " ".join(f"Layer {j+1}. " + ", ".join(f"{c} controls {t}" for c,t in stage)
                 for j,stage in enumerate(stages)))
    el(root,"style").text = """
    .gate {cursor:crosshair}
    .gate:hover line, .gate:hover circle {stroke:#b53514}
    .gate:hover .control {fill:#b53514}
    .gate:hover .link {stroke-width:4}
    """
    rect(0,0,w,h,WHITE)
    label(42,43,"QUANTUM GOLAY CODE    /    [[23, 1, 7]]",16,TEAL,700,ls=1.5)
    label(40,96,f"Logical zero in {depth} parallel layers",43,INK,700,ls=-.8)
    label(w-43,52,f"{cost} CNOTs",35,INK,700,"end")
    label(w-43,85,"23 qubits   /   11 Hadamards",19,SUB,500,"end")
    line(40,120,w-40,120,"#c8d4dc",1.5)
    had(54,154)
    label(77,161,"Hadamard",19)
    dot(228,154,INK)
    label(246,161,"Control",19)
    target(366,154,INK)
    label(388,161,"Target",19)
    label(w-42,161,"Read left to right. Gates in the same shaded band can run together.",19,SUB,500,"end")
    left, right, top, pitch = 186, w-100, 271, 31
    width = (right-left)/depth
    y = lambda q: top + pitch*q
    bottom = y(22)
    label(42,218,"Wire",18,SUB,600)
    label(136,218,"Input",18,SUB,600,"middle")
    label(w-57,218,"Wire",18,SUB,600,"middle")
    for j, stage in enumerate(stages):
        x = left + j*width
        col = [TEAL,BLUE][j%2]
        rect(x+3,188,width-6,bottom-188+21,["#f0f8f7","#f1f5fc"][j%2],9)
        rect(x+11,188,width-22,4,col,2)
        label(x+width/2,219,f"Layer {j+1}",22,col,700,"middle")
        label(x+width/2,242,f"{len(stage)} CNOTs",16,SUB,500,"middle")
    for q in range(23):
        cy = y(q)
        label(41,cy+6,f"q{q}",17,INK,500,mono=True)
        label(w-57,cy+6,f"q{q}",17,INK,500,"middle",True)
        line(94,cy,right+9,cy,"#91a6b8",1.2)
        if q in plus:
            g=el(root,"g",id=f"h-{q}")
            el(g,"title").text=f"Hadamard on q{q}"
            had(136,cy,g)
    shown = []
    for j,stage in enumerate(stages):
        x = left + j*width
        col = [TEAL,BLUE][j%2]
        placed,num = lanes(stage)
        used = []
        for c,t,k in placed:
            cx = round(x+width/2+(k-(num-1)/2)*min(36,(width-49)/max(1,num-1)),2)
            cy, ty = y(c),y(t)
            g = el(root,"g",id=f"cx-{j+1}-{c}-{t}",**{"class":"gate"})
            el(g,"title").text=f"Layer {j+1} · q{c} controls q{t}"
            line(cx,cy,cx,ty,col,2.6,g)
            g[-1].set("class","link")
            dot(cx,cy,col,g)
            g[-1].set("class","control")
            target(cx,ty,col,g)
            used.append((c,t))
        shown.append(sorted(used))
    require(shown == list(map(sorted, stages)), "drawing omitted a gate")
    line(42,bottom+38,w-42,bottom+38,"#c8d4dc",1.5)
    label(42,bottom+75,"Control to target",21,INK,700)
    label(w-43,bottom+75,"Every wire starts at zero. Only the two marked endpoints participate in each gate.",18,SUB,500,"end")
    for j,stage in enumerate(stages):
        x=left+j*width
        col=[TEAL,BLUE][j%2]
        label(x+width/2,bottom+110,f"LAYER {j+1}",15,col,700,"middle",ls=1.3)
        g=sorted(stage)
        rows=(max(widths)+1)//2
        for k,(c,t) in enumerate(g):
            a=k//rows if len(g)>rows else None
            label(x+width/2+(0 if a is None else -1 if a==0 else 1)*48,bottom+135+22*(k%rows),
                  f"{c:02d}→{t:02d}",17,INK,500,"middle",True)
    c,t=sorted(stages[0])[0]
    label(42,bottom+114,"Example",17,SUB)
    label(42,bottom+148,f"{c:02d}→{t:02d}",21,INK,600,mono=True)
    label(42,bottom+179,f"q{c} controls",17,SUB)
    label(42,bottom+203,f"q{t}",17,SUB)
    svg=(ROOT / "output" / path.with_suffix(".svg").name)
    ET.ElementTree(root).write(svg,encoding="utf-8",xml_declaration=True)
    # Decode the plotted geometry, independently of the SVG element IDs.
    view=ET.parse(svg).getroot()
    plotted=[[] for _ in stages]
    for g in view.findall(f"{{{NS}}}g[@class='gate']"):
        link=g.find(f"{{{NS}}}line[@class='link']")
        control,target_circle=g.findall(f"{{{NS}}}circle")
        x=float(link.get('x1'))
        require(x==float(link.get('x2'))==float(control.get('cx'))==float(target_circle.get('cx')), "x mismatch")
        require(link.get('y1')==control.get('cy') and link.get('y2')==target_circle.get('cy'),"y mismatch")
        plotted[int((x-left)//width)].append(tuple((int(c.get('cy'))-top)//pitch for c in (control,target_circle)))
    require(list(map(sorted,plotted))==shown,"SVG readback mismatch")
    plotted_h = [(int(g.find(f"{{{NS}}}rect").get("y")) + 13 - top) // pitch
                 for g in view.findall(f"{{{NS}}}g") if g.get("id", "").startswith("h-")]
    require(sorted(plotted_h) == sorted(plus), "SVG Hadamard mismatch")
    print(f"{svg.name} verified all {cost} control and target positions.")


if __name__ == "__main__":
    for case in CASES:
        draw(case)
