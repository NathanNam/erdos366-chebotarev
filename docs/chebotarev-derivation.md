# From Das–Kadiri–Ng to Spectral96

**Verdict.** Corollary 1.4, equation (1.21), suffices for both estimates with the same positive exponent. The constants may depend on the field. No estimate uniform over fields and no exclusion of exceptional zeros is required. This is a written implication from a cited result. The Lean theorem [upward2Spectral1894](../lean/src/SK1894End.lean) still takes `Spectral96` as a premise.

## Source and exact statement

Sourabhashis Das, Habiba Kadiri and Nathan Ng, [*An effective version of Chebotarev’s density theorem*, arXiv:2508.09480v1, Corollary 1.4, p. 5](https://arxiv.org/pdf/2508.09480v1#page=5) ([HTML](https://arxiv.org/html/2508.09480v1)). The following is the full corollary, with the mathematics typeset in Markdown.

> **Corollary 1.4.** For all \(n_L\geq 2\) and all \(x\) satisfying
>
> \[
> \log x\geq 729n_L(\log d_L)^2,
> \]
>
> we have
>
> \[
> E_C(x)\leq\frac{x^{\beta_0-1}}{\beta_0}+175\,e^{-0.23\sqrt{\frac{\log x}{n_L}}}.\tag{1.21}
> \]
>
> In addition, if \(2\leq n_L\leq 519,\) then
>
> \[
> E_C(x)\leq\frac{x^{\beta_0-1}}{\beta_0}+18458\,e^{-0.25\sqrt{\frac{\log x}{n_L}}}.\tag{1.22}
> \]

The original weighted result is J. C. Lagarias and A. M. Odlyzko, *Effective versions of the Chebotarev density theorem*, in *Algebraic Number Fields*, Academic Press, 1977, pp. 409–464, **Theorem 9.2**. See [the authors’ bibliography](https://websites.umich.edu/lagarias/PUBLICATIONS/papers.html) and [Das–Kadiri–Ng, pp. 2 and 4](https://arxiv.org/pdf/2508.09480v1#page=2), who attribute the weighted form to 9.2 and the later prime count to Theorem 1.3. This audit uses (1.21) directly. It never needs the upper degree limit in (1.22).

## 1. Specialize the quantity being bounded

Fix one field \(F\) from [SK139Prime.lean, lines 21–59](../lean/src/SK139Prime.lean#L21). Take \(K=\mathbb Q,\ L=F,\ G=\operatorname{Gal}(F/\mathbb Q),\ n=n_L=[F:\mathbb Q]=|G|\ge2,\ d=d_L=|\operatorname{disc}F|\). The theorem applies to this normal extension whether or not it has real places. The threshold uses the absolute discriminant, not its \(n\)-th root. All logarithms are natural.

For a conjugacy class \(C\) put \(\delta_C=|C|/n\). With the notation of [pp. 1–3, definition before (1.2), convention after (1.7) and (1.8)](https://arxiv.org/pdf/2508.09480v1#page=1), the relevant quantities are
\[
 \psi_C(x)=\sum_{\substack{p\ \mathrm{unramified},\ m\ge1\\
                     p^m\le x,\ [\sigma_p^m]=C}}\log p,\qquad
 E_C(x)=\frac{|\psi_C(x)-\delta_Cx|}{\delta_Cx}.
\]
Here \(p\) ranges over rational primes, and brackets mean conjugacy class. The prime ideals counted belong to the base \(\mathbb Q\) and have norm \(p\). The weight is \(\log p\) once for each qualifying exponent. The condition for \(m>1\) concerns the power of Frobenius. We will discard all such terms by an upper bound. The paper’s introduction refers once to an ideal in \(\mathcal O_L\) next to the base-field norm. The displayed prime count and its \(\mathfrak p\subset\mathcal O_K\) convention determine the base here. [Equation (3.5), p. 12](https://arxiv.org/pdf/2508.09480v1#page=12), confirms both the base field and the power of the Artin symbol for unramified primes.

Put \(X=\exp(729n(\log d)^2)\), \(a=0.23/\sqrt n\), and \(t=\sqrt{\log x}\). For \(x\ge X\), multiplying (1.21) by \(\delta_Cx\) gives
\[
 |\psi_C(x)-\delta_C x|
 \le \delta_C x\left(\frac{x^{\beta_0-1}}{\beta_0}+175 e^{-a t}\right).
\]
The first summand in parentheses is omitted when there is no exceptional zero.

## 2. Absorb the possible exceptional zero

If there is no such zero set \(B=0\). Otherwise [p. 2, exceptional region and convention after (1.7)](https://arxiv.org/pdf/2508.09480v1#page=2) gives a real zero \(\beta_0\) in the indicated region near 1. It is positive since \(d\ge2\) by the usual discriminant bound for nontrivial number fields, and strictly less than 1 since \(\zeta_F\) has a pole there. Put
\[
 B=\frac{1}{\beta_0}\exp\!\left(\frac{a^2}{4(1-\beta_0)}\right).
\]
Completing the square gives \(-(1-\beta_0)t^2+at\le a^2/(4(1-\beta_0))\), so \(x^{\beta_0-1}/\beta_0\le B e^{-at}\). This \(B\) can be huge. Its existence for each fixed \(F\) is enough. Thus the preceding upper bound is at most \((175+B)x e^{-at}\), uniformly over the classes.

## 3. Remove prime powers and cover every real \(x\ge 2\)

Let \(\theta_C(x)\) denote just the \(m=1\) terms. For \(m\ge2\), each base \(p\le\sqrt x\) contributes at most \((\log x/\log p)\log p\), even if we ignore the Frobenius condition. Therefore
\[
 0\le\psi_C(x)-\theta_C(x)\le\sqrt x\log x,\qquad
 \frac{\sqrt x\log x}{x e^{-at}}
   =t^2e^{-t^2/2+at}
   \le e^{a^2}t^2e^{-t^2/4}\le 4e^{a^2}/e.
\]
For \(2\le x<X\) use \(0\le\theta_C(x)\le x\log x\). The difference from \(\delta_Cx\) is bounded by \(x(1+\log X)\). Thus with
\[
 M=175+B+4e^{a^2}/e+(1+\log X)e^{a\sqrt{\log X}}
\]
we have for **every** class and **every real** \(x\ge2\)
\[
 |\theta_C(x)-\delta_C x|\le M x e^{-a\sqrt{\log x}}. \tag{A}
\]
In particular no unidentified small-\(x\) cutoff remains.

## 4. Read the guard and Frobenius convention literally

[The definition of coefficient](../lean/src/SK139Prime.lean#L21) first tests that **all** places \(v\mid p\) have \(e_v=1\). If any fail the test the coefficient is zero, as required by the unramified sum defining \(\psi_C\). The auxiliary quantities introduced during the analytic proof are not substituted for this sum. For unramified \(p\) all residue extensions are separable, and the inertia subgroup is trivial.

[OAI’s frob and frob_spec](../lean/src/OAI/NumberTheory/Beal/Frobenius.lean#L15) use the congruence
\[
  \operatorname{frob}(v)(z)\equiv z^p\pmod{v}\quad (z\in\mathcal O_F).
\]
Indeed the absolute-value test on the integral difference is precisely membership in \(v\). This is arithmetic Frobenius. The lift is unique at the unramified places and satisfies \(\operatorname{frob}(gv)=g\operatorname{frob}(v)g^{-1}\). See [old_frob_at, old_frob_unique and old_frob_smul](../lean/src/SK163Frob.lean#L16). A choice made at a ramified place has no effect.

**Convention not independently established in the cited text.** The paper uses Artin symbols. I did not locate an explicit residue-power versus inverse convention there. If its convention is geometric, apply (A) to \(C^{-1}\) for the arithmetic class \(C\). Inversion bijects the two classes, preserves their sizes and commutes with taking powers, so the same (A) holds for arithmetic Frobenius in either convention.

## 5. Pass from conjugacy classes to singletons with the place weights

Fix an unramified \(p\), and let \(C_p\) be its arithmetic class. In the Galois extension all \(g_p\) places above \(p\) have the same residue degree \(f\) and \(g_p f=n\). [The local degree](../lean/src/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L78) is \(e_v f_v=f\), so each place contributes \(f/n=1/g_p\) when selected. The transitive action on those places and Frobenius equivariance show that the distinct values form exactly \(C_p\). Conjugating one value to another gives a bijection of their fibers. Each fiber therefore has \(g_p/|C_p|\) members. Consequently
\[
  w_S(p)=\operatorname{coefficient}(S,p)=
  \begin{cases}
    |S\cap C_p|/|C_p| & p\text{ unramified},\\
    0 & p\text{ ramified}.
  \end{cases}
\]
See [old_coefficient_class](../lean/src/SK163Balance.lean#L33) and [old_coefficient_subset](../lean/src/SK163Subset.lean#L34). For \(S=\{\sigma\}\), the weight on matching primes is \(1/|[\sigma]|\). A noncentral singleton cannot itself be substituted for \(C\) in (1.21).

For \(S=G\) or any singleton, write \(\mu_S=|S|/n\) and \(A_S(x)=\operatorname{logSum}(S,x)\). The prime filter and natural floor mean that a prime at \(x\) is included. With \(q_C=|S\cap C|/|C|\), grouping the finite sum gives
\[
 A_S(x)=\sum_C q_C\theta_C(x),\qquad
 \sum_C q_C\delta_C=\sum_C\frac{|S\cap C|}{n}=\mu_S.
\]
Each \(q_C\in[0,1]\) and there are at most \(n\) classes. With \(C_1=nM\), (A) yields
\[
 |R_S(x)|\le C_1 x e^{-a\sqrt{\log x}},\qquad
 R_S(x)=A_S(x)-\mu_S x\qquad (x\ge2). \tag{B}
\]
In particular the main terms are \(x/n\) for a singleton and \(x\) for \(G\). The same \(C_1\) works for every allowed \(S\).

## 6. Partial summation with no upper-endpoint factor

Take \(2\le u\le v\). Abel summation against \(1/t\) on \((u,v]\) gives
\[
 \sum_{u<p\le v}w_S(p)\frac{\log p}{p}-\mu_S\log(v/u)
 =\frac{R_S(v)}{v}-\frac{R_S(u)}{u}
 +\int_u^v\frac{R_S(t)}{t^2}\,dt.
\]
The two constant boundary contributions from \(\mu_S t\) cancel. Put \(s=\sqrt{\log u}\). The remainder endpoints together are at most \(2C_1 e^{-as}\) in absolute value. Using \(y=\sqrt{\log t}\), the integral in absolute value is at most
\[
  2C_1\int_s^\infty y e^{-ay}\,dy
  =\frac{2C_1}{a^2}(1+as)e^{-as}
  \le\frac{4C_1}{a^2}e^{-as/2},
\]
where \(1+z\le2e^{z/2}\) for \(z\ge0\). Set **\(c=a/2\)**. This yields the half-open interval estimate with constant \(2C_1+4C_1/a^2\), independent of \(v\). See [old_abel_exp](../lean/src/SK164Abel.lean#L131).

Now take any allowed nonempty bounded order-connected set \(J\) with \(u=\inf J\ge2,\ v=\sup J\). All points strictly between these endpoints belong to \(J\). Its integral of \(1/t\) equals \(\log(v/u)\) since the endpoints have zero measure. Its prime sum differs from the half-open sum only at up to two endpoints, including the case of a one-point interval. For a prime \(p\ge u\), write \(r=\sqrt{\log p}\). Since \(0\le w_S(p)\le1\) and \(r\ge s\),
\[
 e^{cs}\,w_S(p)\frac{\log p}{p}
 \le r^2 e^{-r^2+cr}
 \le e^{c^2/2}r^2e^{-r^2/2}
 \le 2e^{c^2/2}/e=:D.
\]
Hence \(C_2=2C_1+4C_1/a^2+2D\) works for all endpoint choices. See [old_edges_exp](../lean/src/SK164Edge.lean#L91). The natural floor of \(v\) and membership filter in the Lean interval sum handle precisely these choices.

Finally \(e^{-a\sqrt{\log x}}\le e^{-c\sqrt{\log x}}\) for \(x\ge2\). Use this weaker bound also in (B). The three positive constants \(c,C_1,C_2\) are fixed after \(F\) and before \(S,x,J\), exactly as required by [Estimates and Spectral96](statement-audit.md).

## Verification boundary

| Item | What I checked and what remains external |
|---|---|
| Primary statement | I checked Corollary 1.4, the definition of the sum, the relative normalization (1.8), the exceptional-zero convention and the threshold in the arXiv text. [Section 7.5.5, p. 48](https://arxiv.org/pdf/2508.09480v1#page=48) points to Table 8. For \(n_0=2\) the entries \(174.707,123.643\) and \(728.705\) round up within \(175,729\). I did not redo the numerical tables, audit the full analytic proof, or verify a journal version. |
| Historical attribution | The citation to 9.2 is explicit in Das–Kadiri–Ng. I also checked the [modern transcription, §9](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=36). It has [editorial changes](https://github.com/AareyanManzoor/Lagarias-Odlyzko). I did not verify a facsimile of the 1977 printing. No step uses its numerical constants. |
| Background | The discriminant bound, the pole at 1, decomposition of primes and Frobenius facts are standard background. I did not reprove these from the analytic paper. Frobenius orientation in that paper is unconfirmed and immaterial by §4. The project declarations linked above identify the relevant local conventions. |
| Deduction versus formalization | The calculations in §§1–6 are a paper audit. I checked the algebra against the definitions, including the endpoints and common exponent. They do not constitute a Lean proof of the corollary or a new Lean proof of its implication. The two premises of the checked statement remain explicit. |

