import SK1110End
import SK333Tel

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
variable {I D R B : Type} [Fintype D] [DecidableEq D] [CommRing R] [CommRing B]
  {N : ℕ} (σ : R →+* B) (z : I → B) (t : B)
  (x : Fin (N+1) → D → B) (c : ℕ → D → B) (ps : Program I D R)
set_option maxHeartbeats 1000000

def reverse1111 (j : ℕ) (i : D) : B :=
  if h : j < N then x (Fin.rev ⟨j,h⟩).castSucc i else 0

omit [Fintype D] [DecidableEq D] in
theorem rev1111 (k : Fin N) (i : D) :
    reverse1111 x k.rev.val i = x k.castSucc i := by
  rw [reverse1111,dite_eq_left k.rev.isLt]
  change x k.rev.rev.castSucc i = _
  rw [Fin.rev_rev]

theorem residue1111 (hl : ps.length = N) (f : D → I)
    (A : Matrix D D B) (r : D → B) (i : D) (v : Fin (N+1) → B)
    (h0 : z (f i) = v 0)
    (he : ∀ j : Fin N, z ((ps[j.val]'(by rw [hl];exact j.isLt)).1 i) = v j.succ) :
    (1-t) ∣ line674 σ z t (reverse1111 x) c (x (Fin.last N)) ps f A r i -
      ∑ j, prod333 v j * x j i := by
  let y := suffix674 σ z t (reverse1111 x) c (x (Fin.last N)) ps
  have h := base674 σ z t (reverse1111 x) c (x (Fin.last N)) ps f A r i
  rw [h0] at h
  have ht : y (Fin.last N).val i = x (Fin.last N) i := congrFun (last674 σ z t
    (reverse1111 x) c (x (Fin.last N)) ps hl) i
  have hs (j : Fin N) : (1-t) ∣ y j.castSucc.val i -
      (x j.castSucc i + v j.succ * y j.succ.val i) := by
    have hj := step674 σ z t (reverse1111 x) c (x (Fin.last N)) ps hl j i
    rw [rev1111,he] at hj
    exact hj
  have hd := dvd_add h (anchored333 v (fun j => x j i) (fun j => y j.val i) (1-t) ht hs)
  change _ ∣ _ - v 0 * y 0 i + (v 0 * y 0 i - _) at hd
  rw [sub_add_sub_cancel] at hd
  exact hd

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reverse1111
#print axioms Erdos366.Skeleton.Neutral.rev1111
#print axioms Erdos366.Skeleton.Neutral.residue1111
