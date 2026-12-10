# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jahari–Alikhani Conjecture 2 on the limiting domination roots of square friendship graphs

## Original statement

    For each integer $n\ge 1$, form $F_{4,n}$ from $n$ copies of the four-cycle by identifying one vertex of each copy into a single common vertex. The other vertices are distinct. Let $D_n(z)=\sum_{S}z^{|S|}$, where $S$ ranges over the dominating sets of $F_{4,n}$. Let $L\subseteq\mathbb{C}$ consist of the points $z$ that are roots of $D_n$ for all sufficiently large $n$ or accumulation points of the union $\bigcup_{n\ge 1}\{w\in\mathbb{C}:D_n(w)=0\}$.
    
    Prove or disprove that $L$ is a hyperbola.

## Source or original work

    Somayeh Jahari and Saeid Alikhani, Domination polynomial of generalized friendship and generalized book graphs, arXiv:1501.05856v1 (2015). DOI 10.48550/arXiv.1501.05856. §2, Conjecture 2, printed and PDF p. 7. The square-flower family is defined in §2, pp. 2–3. Definition 1, §3.1, p. 11, gives the meaning of a limit of roots.

## Definitions and assumptions

    A set $S$ dominates a graph if every vertex outside $S$ has a neighbor in $S$. An accumulation point of a set has a point of that set distinct from itself in every open disk centered there. A hyperbola is the full locus $(\operatorname{Re}(w)/a)^2-(\operatorname{Im}(w)/b)^2=1$, where $w=u(z-c)$ for some $c,u\in\mathbb{C}$ with $|u|=1$ and some real $a,b>0$.

## Source attribution

Authors: Somayeh Jahari, Saeid Alikhani

Location: §2, Conjecture 2, printed and PDF p. 7. The square-flower family is defined in §2, pp. 2–3. Definition 1, §3.1, p. 11, gives the meaning of a limit of roots.

Jahari and Alikhani pose the conjecture and give the graph-polynomial recurrence in Theorem 4. The pinned TrureTuring note uses the Beraha–Kahane–Weiss theorem in Sokal’s analytic form and an isolation argument to give a written refutation. The recorded scratch Lean declarations verify the graph-polynomial identity.

Previous manuscript commit: `cde0c5cb6a8b5891e7dd8c7fa3c148183e851685`

## 中文题面

对每个整数 $n\ge 1$，取 $n$ 个四边形循环图，各选一个顶点并把它们合并为一个公共顶点，其余顶点彼此不同，所得图记为 $F_{4,n}$。记 $D_n(z)=\sum_{S}z^{|S|}$，其中 $S$ 遍历 $F_{4,n}$ 的支配集。将对所有充分大的 $n$ 都是 $D_n$ 的根的点，以及根集的并 $\bigcup_{n\ge 1}\{w\in\mathbb{C}:D_n(w)=0\}$ 的聚点，一并记入集合 $L\subseteq\mathbb{C}$。

证明或否证 $L$ 是一条双曲线。
