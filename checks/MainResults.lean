import Further

/- A small reading guide. This file adds no hypotheses or project declarations.
   Run after building WeightedGrowth and Further, with both objects on LEAN_PATH. -/

-- Theorem A. Distinct letter values and the cumulative letter count.
#print WG.Rate.letters
#print WG.Rate.products
#print WG.Rate.omegaRate
#check WG.Rate.rateEquality
#print axioms WG.Rate.rateEquality
#check WG.Large.theoremA
#print axioms WG.Large.theoremA

-- Theorem B. Compare the predicates before comparing the conclusions.
#print WG.Public.ball
#print WG.Public.Free
#print WG.Public.Law
#check WG.Public.matrix
#print axioms WG.Public.matrix
#print WG.Journal.Weak
#print WG.Journal.Roots
#print WG.Journal.Subexp
#print WG.Journal.FreeInside
#print WG.Journal.LinearClaim
#check WG.Journal.real_ball_iff
#check WG.Journal.conjecture44
#print axioms WG.Journal.conjecture44
#check WG.Journal.independent_generators
#print axioms WG.Journal.independent_generators

-- Theorem C. Separate rational inputs, canonical bit strings and all strings.
#print WG.Uniform.TheoremC
#check WG.Uniform.theoremC
#print axioms WG.Uniform.theoremC
#print WG.EndToEnd.FullTime
#check WG.EndToEnd.full_time
#print axioms WG.EndToEnd.full_time
#print WG.Valid.AllStrings
#check WG.Valid.allStrings
#print axioms WG.Valid.allStrings

-- Dimension two. The exact identity and the separate scan bound.
#print WG.Eight.lhs
#print WG.Eight.rhs
#check WG.Eight.optimal
#print axioms WG.Eight.optimal
#check WG.Scan.threeScans
#print axioms WG.Scan.threeScans
