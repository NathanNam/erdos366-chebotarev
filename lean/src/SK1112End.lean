import SK1111End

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


open Matrix Erdos366.Chain
variable {H D K B : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [Field K] [CommRing B] {N : ℕ} (W : Plan692 H D N) {φ : K →+* ℂ}
    (R : Run692 K W φ)
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

theorem lanes1112 : R.ps.length = N :=
  (length1054 R.hp).trans W.len

theorem address1112 (k : Fin N) (i : D) :
    align1074 W ((R.ps[k.val]'(by rw [lanes1112 W R];exact k.isLt)).1 i) =
      Sum.inr (k,i) := by
  have hp := prepared_edges W.ρ _ R.hp
  have hl := lanes1112 W R
  have hj : k.val < (R.ps.map Prod.fst).length := by simp [hl]
  have he := congrArg (fun l : List (D → H) => l[k.val]?) hp
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem (by simp [W.len]),
    List.getElem_map,List.getElem_map,Option.some.injEq] at he
  rw [he]
  exact next1074 W (Fin.cast W.len.symm k) i

theorem aligned1112 (σ : K →+* B) (z : Edge1074 D N → B) (t : B)
    (x : Fin (N+1) → D → B) (c : ℕ → D → B) (A : Matrix D D B) (r : D → B) (i : D) :
    let v := Fin.cases (motive:=fun _ : Fin (N+1) => B)
      (z (.inl i)) (fun k => z (.inr (k,i)))
    (1-t) ∣ line674 σ (z ∘ align1074 W) t (reverse1111 x) c
      (x (Fin.last N)) R.ps W.e A r i - ∑ j, prod333 v j * x j i := by
  intro v
  refine residue1111 _ _ _ _ _ _ (lanes1112 W R) _ _ _ _ _ ?_ ?_
  · simp [v,root1074]
  intro j
  simp [v,address1112]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lanes1112
#print axioms Erdos366.Skeleton.Neutral.address1112
#print axioms Erdos366.Skeleton.Neutral.aligned1112
