# An all-length bound using primitive lists of positions

**Computer-assisted theorem.** For every integer $N\ge6$,
$$
  \max_{\substack{a,q_0\in\mathbb Z\\ 0<|q_0|\le10^{2733}}}
  \#\{0\le i<N : a+q_0i \text{ is a square}\}=Q_{24}(N).
$$
Here $Q_{24}(N)$ is the count in $1+24i$ and zero is a square.
The theorem uses [González-Jiménez and Xarles through length 52](https://arxiv.org/abs/1301.5122),
the [determinant estimate](strong-reductions.pdf) and two runs of the
[elliptic curve verifier](../verification/rank_window.cpp). It assumes
no height conjecture. The [weighted determinant](weighted-signs.pdf)
strengthens this to $10^{3135}$ with exactly the same finite inputs.

## 1. Removing the common divisor of the offsets

Suppose an arbitrary counterexample has $K$ hits. The published result
gives $N>52$, so $K\ge13$. Normalize as in
[Section 6 of the computation note](rank-window.md). We have
$$
  0=n_0<n_1<\cdots<n_{K-1}<t_K<3K^2/8,\quad x_i^2=a+qn_i,\quad
  (a,q)=1,\quad 2\le q\le4|q_0|.
$$
Here $t_K$ is the zero-based index of the $K$th benchmark hit. The
normalized step is odd or divisible by eight. For $13\le K\le21$
the first calculation of Section 3 gives $q>2^{16000}$. For $K\ge22$
we have $q\ge4\cdot10^{23}$ by the prime-factor theorem and the
exclusion of the normalized step $24$.

For $22\le K<500$ the benchmark formulas give $t_K\le195(K-20)$.
Choose $j$ maximizing $n_j-195j$. This value is nonnegative, so
$j<K-20$. The offsets $s_i=n_{j+i}-n_j$ satisfy
$$
                0=s_0<s_1<\cdots<s_{20},\qquad s_i\le195i.
$$
We now replace $s_i$ by $s'_i=s_i/g$, where
$g=\gcd(s_1,\ldots,s_{20})\le195$. Crucially, after this change there
is a **primitive progression** of step $q'$ with
$$
       q\le q'\le195q,\qquad
       x_{j+i}^2/u^2=A'+q's'_i\quad(0\le i\le20)
$$
for some positive integer $u$ dividing all the indicated roots.

Indeed put $A=x_j^2$, $B=gq$ and $c=\gcd(A,B)$. Then $c\mid g$
because $(A,q)=1$. If $p^e\parallel c$ with $e$ odd, all
$A+Bs'_i$ are squares divisible by $p^e$, hence by $p^{e+1}$. Taking
$i=0$ and then any $s'_i$ prime to $p$ shows $p^{e+1}\mid A,B$,
a contradiction. Thus $c=u^2$. Take $A'=A/c$ and $q'=B/c$.
If $q'$ is even then $A'$ is odd and all these odd squares are
$1\bmod8$. Some $s'_i$ is odd, so $8\mid q'$ as required by the
verifier. The new list still satisfies $s'_i\le195i$.

## 2. Numerical inputs and conclusion

The computation in Section 3 excludes every such list with
$\gcd(s'_1,\ldots,s'_{20})=1$ in the interval
$4\cdot10^{23}\le q'\le 2^{16000}$. Since $195<2^8$, this proves the
first line below. The second follows from the determinant with nine
Taylor columns in [Section 2 of the step proof](strong-reductions.pdf).
At $K=500$ the determinant gives
$$
 \log q\ \ge\ \frac{499}{500}
 \left(2\sum_{j=2}^{486}\log p_j
        -\frac{500}{9}\log500-10\log(3\cdot500^2/8)\right)>6296,
$$
where $p_j$ is the $j$th prime. The lower bound increases by more than
$23/2$ per unit of $K$. Thus we have proved
$$
 W=\log q>
 \begin{cases}
 15992\log 2 & 13\le K<500,\\
 6296+(23/2)(K-500)&K\ge500 .
 \end{cases}                                                     \tag{1}
$$
In both cases $W>2733\log10+\log4$. The original step therefore
exceeds $10^{2733}$ in absolute value. Step $24$ is in the range of
the asserted maximum, completing the proof.

## 3. Reproduction

Run `make -C strong check-factor THREADS=28` from the repository root.
This runs the two searches and the [scalar checks](../tests/check_factor.py).
The arithmetic tests are those of
[Sections 1–4 of the computation note](rank-window.md).

For $13\le K\le21$ run the early search in Section 5 of that note
with $B=16000$, leaving $r=13$, $L=W=156$ and $q_{\min}=2$ unchanged.
Here $H_0=32052$ and $(3H_0+112)256<2^{31}$. Of $261\,390$ shapes,
$90\,196$ are excluded, retaining $401\,766$ of $620\,620$ translated
quartets. The prefix counts for $K=13,\ldots,21$ are $8\,682$,
$17\,913$, $23\,710$, $46\,689$, $61\,361$, $116\,809$, $151\,513$,
$282\,751$ and $368\,168$. The greatest depth in every case is six.
This short run is available separately as `make -C strong check-factor-early`.
Thus neither step theorem needs the separate
[proof through length 1002](profile-window.pdf).

For $22\le K<500$ use
$r=21$, arithmetic span $L=6000$, table span $3900$, and $B=16000$.
The sharper bound in Section 2 there gives $H_0=16886$. In the rank-one
integer comparison $(3H_0+C_u)4^j<(3\cdot16886+112)256<2^{31}$,
and the rank-two numerator is less than
$4\cdot16886\cdot192\cdot40000<2^{63}$. The other integer bounds are
unchanged. The search uses the prefix inequalities above and skips a
complete list only if the positive offsets have a common divisor greater
than one.

| Quantity | Count |
|---|---:|
| Primitive shapes up to reflection | 4,111,193,883 |
| Shapes excluded by rank one | 965,888,285 |
| Translated quartets | 9,878,896,300 |
| Translated quartets retained after rank one | 7,523,062,262 |
| Auxiliary points tested | 65,650,734 |
| Successful rank-two tests | 12,076,430 |
| Translated quartets retained after both tests | 7,498,909,402 |
| Starting pairs | 56,940 |
| Prefixes visited, starting with the pairs and zero | 24,582,703,175 |
| Complete lists with a common divisor greater than one | 3 |
| Complete lists with relatively prime offsets | 0 |

GCC and Clang 16 produced identical counts for each search. The
[regression test](../tests/check_verifier.cpp) contains one of the
three lists, which is realized by the progression $25+12n$. Its
positive offsets have gcd two. For this example the progression
after division has step $24$, below the lower endpoint. For a putative
counterexample Section 1 proves that the step after division is at
least $4\cdot10^{23}$.

## 4. Consequences for two conjectural approaches

For these implications take a least counterexample. By the
[length proof](profile-window.pdf), $K\ge53$. Neither implication is
needed for the theorem.

* A counterexample violates the inequality of
  [van Frankenhuijsen, Conjecture 3.4](https://arxiv.org/pdf/2010.09493#page=10)
  even with $9$ in place of $4$, in degree at most eight. Indeed,
  $h\le d+r_{\rm fin}+1+9\sqrt h$ implies
  $h\le(8/7)(d+r_{\rm fin}+163)$ by $9\sqrt h\le h/8+162$.
  The [field comparison](falsifiable-abc.pdf) and
  [five-hit inequality (2)](pivot-abc.md) would then give
  $W<132\log K+5216$. At $K=500$ this is less than $6296$ and the
  derivative is at most $132/500$ thereafter.
* The same bound on $W$ from below gives a [reduction counting prime
  ideals](factor-count.md) under a proposed extension of Baker's
  explicit rational $abc$ conjecture. That extension remains a separate
  number-field hypothesis.
