import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {A : Type} [Finite A] [AddCommGroup A]
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

def measureRead (P : Probe L I Y) (label : ∀ i, A → Y i) : Asymptotic u :=
  (P.read label : Read L (fun _ => Env.atom I A)).cost

theorem read_bound (P : Probe L I Y) (h : Probe.tap 0 ≤ P) (label : ∀ i, A → Y i) :
    measureRead P label ≤ P.len := by
  have ht : ∀ᶠ i in u, (Env.atom I A).Typed I (label i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hc := (Probe.read_ub_bot ht P).cost
  rwa [Read.cost_bot,zero_add,Probe.defect_of_ge h,Probe.len_tap_zero,sub_zero] at hc

theorem read_interval {P Q : Probe L I Y} (h : Probe.tap 0 ≤ P) (hq : P ≤ Q)
    (label : ∀ i, A → Y i) (hs : Q.len ≤ measureRead Q label) :
    measureRead P label = P.len := by
  have ht : ∀ᶠ i in u, (Env.atom I A).Typed I (label i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hc := hs.trans (Probe.read_ub ht Q P).cost
  rw [Probe.defect_of_ge hq,← add_sub_assoc,le_sub_iff_add_le,add_comm] at hc
  exact le_antisymm (read_bound P h label) (le_of_add_le_add_right hc)

theorem read_compare (P : Probe L I Y) (Q : Probe L I X)
    (label : ∀ i, A → Y i) (lift : ∀ i, A → X i)
    (hc : ∀ (Ω : World L) (x : Ω.Val (fun _ => A)), Ω.Typed I x → Ω.At 0 x →
      Ω.Has Q (fun j ω => lift j (x j ω)) → Ω.Has P (fun j ω => label j (x j ω))) :
    measureRead P label ≤ measureRead Q lift := by
  have ht : ∀ᶠ i in u, (Env.atom I A).Typed I (label i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hs : ∀ᶠ i in u, (Env.atom I A).Typed I (lift i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  apply Read.cost_mono
  apply Read.le_iff.mpr
  intro Ω x
  rw [World.sees_read ht,World.sees_read hs]
  exact fun ⟨hx,hf⟩ => ⟨hx,hc Ω x (World.assigns_atom.mp hx).1 (World.assigns_atom.mp hx).2 hf⟩

theorem read_id (P : Probe L I (fun _ => A)) (h : Probe.tap 0 ≤ P) :
    measureRead P (fun _ => id) = P.len := by
  rw [measureRead,Probe.cost_read_id,Probe.defect_of_ge h,Probe.len_tap_zero,sub_zero]

end
end Erdos366.Columns
