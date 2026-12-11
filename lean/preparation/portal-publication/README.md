# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    How does the sum constraint change the weighted halving-partition polynomials?

## Original statement

    How does requiring the parts to sum to the starting integer change the polynomial that assigns a factor of $t$ to each step with $q_i=1$? Give the following comparison with the classical Stern polynomial for every $n\ge1$ as an identity in $\mathbb Z[t]$.
    $$S_n(t)-P_n(t)=\sum_{\substack{e\in E_n\\C(e)=\varnothing}}t^{u(e)}
    +\sum_{e\in E_n}\sum_{k\in C(e)}\bigl(t^{u(e)}-t^{u_k(e)}\bigr).$$
    The first sum accounts for expansions with no admissible cut. The second adjusts the weight to count the ones among the rounding digits below the cut. At $n=0$ show that $P_0(t)=1$.

## Source or original work

    Max A. Alekseyev, Halving Partitions and Hyperbinary Expansions, arXiv version 1 dated October 31, 2026. The weighted question is in the third paragraph of Section 6 on printed page 18.

## Definitions and assumptions

    A halving partition of $n\ge 1$ is a finite ordered list $(p_1,\ldots,p_k)$ of positive integers with sum $n$. Put $p_0=n$. Each $p_i$ is a floor or ceiling half of $p_{i-1}$. When the two halves coincide, there is one possible next part. Repetitions of parts are allowed. The empty list is the unique halving partition of zero.
    
    For each step let $q_i\in\{0,1,2\}$ be the unique digit satisfying $p_{i-1}=2p_i+q_i-1$. For a nonempty chain obeying the halving rule, the requirement that the parts sum to $n$ is equivalent to $\sum_{i=1}^k q_i=k-p_k$. Define $P_n(t)$ by summing $t^{\#\{i:1\le i\le k,\ q_i=1\}}$ over the halving partitions of $n$.
    
    For $n\ge 1$, let $E_n$ consist of all finitely supported digit sequences $e=(e_0,e_1,\ldots)$ with $e_j\in\{0,1,2\}$ and $\sum_{j\ge0}e_j2^j=n-1$. Write $u(e)=\#\{j\ge0:e_j=1\}$ and $u_k(e)=\#\{0\le j<k:e_j=1\}$. The classical Stern polynomial is $S_n(t)=\sum_{e\in E_n}t^{u(e)}$.
    
    For $e\in E_n$, let $C(e)$ be the set of admissible cuts, namely all integers $k\ge1$ with $e_j\in\{0,1\}$ for every $j\ge k$ and
    $$1+\sum_{0\le j<k}e_j+\sum_{j\ge k}e_j2^{j-k}=k.$$

## Source attribution

Authors: Max A. Alekseyev

Location: Section 6, third paragraph, printed page 18, for the question. Definition 1, Lemma 11, and Equation A14, printed pages 1, 9, and 22, imply the registered identity.

Registration kind: `written-result`

Max A. Alekseyev posed the weighted question in Section 6 and proved the unique admissible cut correspondence in Lemma 11. The frozen identity follows from that correspondence, the full Stern weights in Equation A14, and the empty partition convention in Definition 1. Clark Kimberling introduced halving partitions in the OEIS. S. Klavžar, U. Milutinović, and C. Petr identified the unrestricted digit weights with the classical Stern polynomials.

Previous manuscript commit: `75bbbd8328762867898e13fc2d9f4055b262d485`

## 中文题面

要求分拆各项之和等于起始整数时，每遇到一个 $q_i=1$ 就乘以 $t$ 所得的多项式会怎样改变？对每个 $n\ge1$，请证明它和经典 Stern 多项式在 $\mathbb Z[t]$ 中满足下列恒等式。
$$S_n(t)-P_n(t)=\sum_{\substack{e\in E_n\\C(e)=\varnothing}}t^{u(e)}
+\sum_{e\in E_n}\sum_{k\in C(e)}\bigl(t^{u(e)}-t^{u_k(e)}\bigr).$$
第一个和计算没有容许切分位置的展开。第二个和调整权重，使指数只计算切分位置以下的舍入数字中的一。当 $n=0$ 时，证明 $P_0(t)=1$。
