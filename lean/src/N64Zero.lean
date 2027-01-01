import N64Copies

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]

theorem all_zero (Q : BProbe L I (V r X))
    (hk : ∀ w, w ∈ killed C Q) : Q.cap = 0 := by
  classical
  apply BProbe.cap_eq_zero.mpr
  apply le_bot_iff.mp
  refine BProbe.le_iff.mpr fun W x hx => ?_
  let f (j : r) := column C (Pi.single j 1)
  have h (j : r) : W.Has Q.raw (fun i y => f j i (x i y j)) := by
    have ht := BProbe.tap_map (X := V r X) (Y := X) (x := x) (a := 0) hx (fun _ a => a j)
    have hq : Q.pull (f j) = ⊥ := (killed_iff C Q _).mp (hk _)
    have hp : W.Has (Q.pull (f j)).raw (fun i ω => x i ω j) :=
      ht.mono (BProbe.raw_mono hq.le)
    exact ((BProbe.has_pull (F := Q) (f := f j) (x := fun i ω => x i ω j)).mp hp).2
  have hsum := World.has_sum (d := Finset.univ) (fun j _ => h j)
  apply hsum.congr
  filter_upwards [C.zero,C.one] with i hz ho
  funext y k
  simp only [Finset.sum_apply]
  change (∑ j, C.rep ((Pi.single j 1 : r → R) k) i * x i y j) = _
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same,ho,one_mul]
  · exact fun j _ hj => by rw [Pi.single_eq_of_ne (Ne.symm hj),hz,zero_mul]
  · simp

theorem kill_sup (P Q : BProbe L I (V r X)) :
    killed C (P ⊔ Q) = killed C P ⊓ killed C Q := by
  ext w
  rw [Submodule.mem_inf,killed_iff,killed_iff,killed_iff,BProbe.pull_sup,sup_eq_bot_iff]


end
end Erdos366.Drop
