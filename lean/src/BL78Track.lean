import BL78Code

namespace Erdos366.JointGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}

variable {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {out : ∀ b, (ι → ℤ) → Words F (d b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N}

def Recorded (T : Series u) (tag : β → Sector) (I : Sector) (s : Tree β Unit)
    (code : Codes g d out) (φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N)
    (z : ∀ v, Input T (F v) J (n v)) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Λ : Ctx T Q) (j : ∀ i, Q i → ∀ b, Words F (d b)) (b : Asymptotic u)
    (y : ∀ i, Q i → RawRows F N) (e : ∀ i, Q i ≃ Domain z i),
    FreePath (warm T tag F d |(0:ℝ)| 0) Λ j b ∧
    Stable Λ I (cross F N) (pull (inputs φ (ports g) (fun _ => decode code)) j) s y ∧
    (product z).Iso Λ e ∧ ∀ᶠ i in u, ∀ w v,
      y i w v = packIn (F v) (n v) (N v) ((z v).val i (e i w v)) ()

omit [Fintype ι] [∀ b, Fintype (A b)] in
/-- Transport the extension to the original joint words. The map is
allowed to use the entire coordinate set off the set of agreement. -/
theorem joint_tracks {z : ∀ v, Input T (F v) J (n v)} (ho : Ordered I s)
    (code : Codes g d out) (pad : Pads u g out φ)
    (a : Grouped tag d N I s z) : Recorded T tag I s code φ z := by
  obtain ⟨Q,_,_,Λ,j,b,y,e,p,r,t,f⟩ := a
  obtain ⟨A,_,_,Ω,k,c,q,h,eq⟩ := lift_path p (desks_iso T F tag d)
  have run := map_stable (r := cross F N) ho (fun _ => erase F N)
    (fun x i a b => erase_mul x i a b) (stable_pull r h.ext)
  have same : ∀ᶠ i in u, ∀ a,
      (fun w => erase F N (feed F d N a i (j i (c i w)))) =
      pull (inputs φ (ports g) (fun _ => decode code)) k a i := by
    filter_upwards [erase_code code pad] with i hi
    intro a
    funext w
    rw [← eq]
    exact hi a (k i w)
  obtain ⟨law,ev⟩ := change_stable run same
  refine ⟨_,_,_,_,_,_,_,_,q,law,t.trans h,?_⟩
  filter_upwards [f,ev] with i hi he
  intro w v
  rw [← he]
  exact congrArg (fun x => x ()) (hi (c i w) v)

end
end Erdos366.JointGate
