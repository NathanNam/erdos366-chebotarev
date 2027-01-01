import SK1159Convert

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Gauss Real Finset PowerPrice
set_option maxHeartbeats 4700000
set_option maxRecDepth 64000
variable {K B X J Λ : Type} [Field K] [Field B] [Fintype X] [Nonempty X] [Fintype J]
    {ι : J → Type} [∀ j, Fintype (ι j)] (R : Rig K X ι)
    (b : ℕ) (hb : 0 < b) (hs : b^2 ≤ Nat.card X)
    {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (r : ∀ a, D a → Fin (N a+1) → X → K)
    (hr : ∀ a i k x, IsIntegral ℤ (r a i k x))
    (Q : Arena K B) (p : PriceAt B)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S : ℝ)
    (m : (Σ a, D a) → ℝ) (α : ℝ)
    (q : ∀ j, ι j → ℝ)

local notation "auxSlot" => aux1106 (D:=D) (J:=Var X ι) (n:=last999 b) N
local notation "rawTrial" => cut1158 R b hb hs
local notation "w₀" => load1107 N (last999 b) freq t S b (PowerPrice.extend X (PowerPrice.wt q b) 0) m α 0


omit [Fintype X] [Nonempty X] in
theorem score1159 (hq : Q.Generic p) (j : J) (l : ℝ)
    (h : ∀ i, S^2*l ≤ q j i) (x : X) :
    p.av (signal1159 R b N Q freq t S m α q j x) ≤ exp (-(S^2*l/b)) := by
  let z := sig (Q.x w₀ ∘ auxSlot)
  have he (i : ι j) : p.av (z j i) = exp (-(q j i/b)) :=
    hq.av_x w₀ (auxSlot (.inl ⟨j,i⟩))
  change p.av (∑ i, z j i * Q.emb (R.coeff j i x)) ≤ _
  refine sum_induction _ (fun y => p.av y ≤ exp (-(S^2*l/b)))
    (fun _ _ a c => (p.ultra ..).trans (max_le a c)) (by rw [map_zero]; positivity) ?_
  intro i _
  rw [map_mul]
  refine (mul_le_of_le_one_right (p.av.nonneg _) (abv_le_one_of_isIntegral p.ultra
    ((R.integral j i x).map Q.emb.toIntAlgHom))).trans ?_
  rw [he]
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (h i) (by positivity)))

omit [Nonempty X] in
theorem free1159 (j : J) (h : ∀ i, R.tap.Has (up (-S)) (R.coeff j i)) :
    frozen1159 R b N r Q p freq t S m α q +
      Body.tap p.lab (up (-S)) (signal1159 R b N Q freq t S m α q j) =
      frozen1159 R b N r Q p freq t S m α q := by
  have ht : R.tap.Has (up (-S)) (signal1159 R b N Q freq t S m α q j) := by
    intro x y hxy
    simp only [signal1159,Rig.signal,h _ hxy]
  rw [frozen1159,add_right_comm,Body.tap,← Body.view_sup,sup_eq_left.mpr ht.copy_le]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.score1159
#print axioms Erdos366.Skeleton.Neutral.free1159
