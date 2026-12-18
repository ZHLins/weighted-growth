# How large is the cyclotomic sum?

This note gives a paper argument beyond the Lean development. It uses [Kevin Ford, The distribution of integers with a divisor in a given interval, Annals of Mathematics 168 (2008), 367–433](https://annals.math.princeton.edu/2008/168-2/p01). The two inputs are [Corollary 2 and Theorem 3, p. 372](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=6). Neither those inputs nor the asymptotic deductions below are claimed as formalized.

For positive integers $d$ define
$$
T_d=\{mn:m,n\ge1,\ (m,n)=1,\ \varphi(m)+\varphi(n)\le d\},
\qquad R_d=\sum_{t\in T_d}\varphi(t).
$$
Set $\delta=1-(1+\log\log 2)/\log 2$ and $D(Y)=(\log Y)^\delta(\log\log Y)^{3/2}$ for large $Y$. All logarithms are natural. The estimates are
$$
|T_d|\asymp d^2/D(d),\qquad R_d\asymp d^4/D(d).
$$
They determine the size of the count appearing in Theorem C.1. The least length of a common identity is bounded below by a constant times $d^4/D(d)$. The argument supplies no matching construction of words.

## A moment estimate

Write $\mathcal H(x,Y)$ for the integers $t\le x$ with a divisor in $(Y,2Y]$. For all large $Y$, all $x\ge Y^2$ and $k=1,3$,
$$
\sum_{t\in\mathcal H(x,Y)} (t/\varphi(t))^k\ll_k x/D(Y).                 \tag{1}
$$
Indeed, put $g(1)=1$, set $g(p)=(1-1/p)^{-k}-1$ on primes, extend multiplicatively to squarefree integers, and set $g$ to zero elsewhere. Then $(t/\varphi(t))^k=\sum_{a\mid t}g(a)$ and $0\le g(p)\ll_k1/p$. The Euler products for
$$
\sum_a g(a)/\sqrt a \quad\text{and}\quad \sum_a\tau(a)g(a)/a
$$
converge, since their factors are $1+O_k(p^{-3/2})$ and $1+O_k(p^{-2})$ respectively. Here $\tau$ counts positive divisors.

For $a>\sqrt Y$ there are at most $x/a$ multiples. Their total weighted contribution after expansion is at most
$$
xY^{-1/4}\sum_a g(a)/\sqrt a \ll_k x/D(Y).
$$
For $a\le\sqrt Y$, take any witness $r\mid t$ in the interval and write $t=rs$. If $a\mid t$, some factorization $a=bc$ has $b\mid r$ and $c\mid s$ (take $b=(a,r)$). Then $t/a$ has a divisor $r/b\in(Y/b,2Y/b]$. Apply Ford's Corollary 2 with upper bound $x/a$, lower endpoint $Y/b$ and ratio two. The two parameters in the minimum are $Y/b$ and $x/(cY)$, both at least $\sqrt Y$. In particular $1\le Y/b\le x/(2a)$, and the minimum is at most $Y$. The estimate is $O(x/(aD(Y)))$ per factorization, uniformly. Sum over at most $\tau(a)$ choices and use the second convergent series. This proves (1).

## Upper estimates

For any allowed representation put $M=\max(m,n)$. Small $M\le 2\sqrt d$ gives $t\le4d$. Cover larger $M$ by intervals $(Y,2Y]$ with $Y=2^j d$, $j\in\mathbb Z$ and $Y\ge\sqrt d$. The intervals meet without gaps, and overlaps with the small range do no harm. In each interval $t\in\mathcal H(4Y^2,Y)$. For $Y<d$ use (1) with $k=1$ and $D(Y)\asymp D(d)$. Summing $O(Y^2/D(d))$ over these intervals gives $O(d^2/D(d))$.

When $Y\ge d$, the divisibility $M\mid t$ gives
$$
 t/\varphi(t)\ \ge\ M/\varphi(M)\ >\ Y/d .
$$
Use (1) with $k=3$. The cardinality contributed by this interval is at most a constant times $Y^2(d/Y)^3/D(Y)$. The geometric sum is again $O(d^2/D(d))$. This proves the upper estimate for $|T_d|$. Coprimality gives $\varphi(t)=\varphi(m)\varphi(n)\le d^2/4$, proving the upper estimate for $R_d$.

## Lower estimates

Take $Y=\lfloor d/3\rfloor$, $x=Y^2$. Let $S$ consist of squarefree $t\in\mathcal H(x,Y)$ with $x/2<t\le x$. Ford's Theorem 3 applies with $y=Y$, $z=2Y$, $\Delta=x/2$. Indeed $y=\sqrt x$, $x/\log y\le\Delta\le x$ and $y+K y^{1/5}\log y\le 2y\le x$ for all sufficiently large $Y$ and the fixed constant $K$ there. With Corollary 2 this gives $|S|\asymp x/D(Y)$. Each $t=rs$ in this set has a choice $Y<r\le2Y$, $s\le Y$ with coprime factors since $t$ is squarefree. Then $\varphi(r)+\varphi(s)\le3Y\le d$, so $S\subseteq T_d$. Finally, Cauchy–Schwarz and (1) give
$$
 R_d\ \ge\ \sum_{t\in S}\varphi(t)
 \ \ge\ \frac{x}{2}\frac{|S|^2}{\sum_{t\in S}t/\varphi(t)}
 \ \gg\ \frac{x^2}{D(Y)}.
$$
This proves both lower estimates. The short-interval squarefree count and the moment estimate serve different purposes. The former supplies large products with coprime factors. The latter controls the loss from the totient weight and the tail of factors exceeding the dimension.
