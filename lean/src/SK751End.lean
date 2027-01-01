import SK744End
import SK593End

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


open Matrix Finset Erdos366.Noise Erdos366.A6 WindowPrice
open scoped BigOperators
variable {D J X K : Type} [LinearOrder D] [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (φ : K →+* ℂ)
    (s : Fin N → Bands D) (π : Fin N → J) (f : Fin N → X → ℂ)
set_option maxHeartbeats 2000000
set_option maxRecDepth 17000

theorem center751 (hπ : ∀ i j, P.page i j = π j)
    (hf : ∀ j x i, φ ((P.win i).x x : K) = (s j).x (f j x) i) (c : Fin N → ℂ) :
    ∃ μ : ℕ → D → ℂ, ∀ j (u : J → X) i,
      φ ((P.win i).x (u (P.page i j)) : K) - μ j.rev.val i =
        (s j).x (f j (u (π j)) - c j) i := by
  let μ (n : ℕ) := if h : n < N then
    (s (Fin.rev ⟨n,h⟩)).x (c (Fin.rev ⟨n,h⟩)) else 0
  refine ⟨μ,?_⟩
  intro j u i
  have hm : μ j.rev.val = (s j).x (c j) := by
    unfold μ
    rw [dite_eq_left j.rev.isLt]
    change (s j.rev.rev).x (c j.rev.rev) = _
    rw [Fin.rev_rev]
  rw [hπ,hf j,hm]
  unfold Bands.x
  split <;> simp

variable [Fintype J] [Fintype X] [Nonempty X]

theorem variance751 (j : Fin N) (c : ℂ) :
    rmean (fun u : J → X => ‖f j (u (π j)) - c‖^2) = rmean (fun x => ‖f j x - c‖^2) := by
  have he := expect_pi_eval (X:=fun _ : J => X) (π j) (fun x => ‖f j x - c‖^2)
  simpa only [expect_eq_sum_div_card,div_eq_inv_mul,Finset.card_univ,rmean] using he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.center751
#print axioms Erdos366.Skeleton.Neutral.variance751
