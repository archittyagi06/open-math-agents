# Erdős #1052, distinct leaf weights

The offline desk assigned the e(3)=7 branch with no 5 or 7 and with 11. Locally adapted the parent #41764's Graham weight argument by charging the finite set of exceptional leaves 11, 23, 29 at most once. A uniform base 17/16 covers all other leaves per unit of their 3-adic cost (17 costs at least two). With the Mersenne estimate the resulting exact bound is 9365627335/4825978542 < 2, even without the a residue restrictions or the condition that 11 divides n.

Before local Lean checking, the exact step turned out to have an older open PR #47065 by hkvst with a successful checker run. That proof also distinguishes 11 and 23 and eliminates 29 entirely (29+1 contains 5, so 29 cannot be a leaf). It supersedes this local attempt. No duplicate was submitted.
