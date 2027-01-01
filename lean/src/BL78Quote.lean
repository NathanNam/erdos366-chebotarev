import BL78Track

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

open Erdos366.GuardShift Erdos366.Projection
variable {l : ∀ v, Layout I J (n v)} {z : ∀ v, Input T (F v) J (n v)}
    {q : List (Slot n)} {h : ℝ} {c : Slot n → ℝ}

def pick (F : V → Type) [∀ v, Field (F v)] (N : V → ℕ) (k : Slot n) (_ : α) :=
  getCoeff N (fun v (_ : Unit) => F v) k.1 k.2.val ()

def request (T : Series u) (tag : β → Sector) (I : Sector) (s : Tree β Unit)
    (code : Codes g d out) (φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N)
    (q : List (Slot n)) (h : ℝ) (c : Slot n → ℝ) (hc : ∀ k, c k ∈ Set.Icc (0:ℝ) 1) :=
  Quote T tag code I (cross F N) φ s (pick F N) q h c hc

/-- The actual joint code, not separate requests. At zero every full
list has the same attained price, even with interleaving and repeats. -/
theorem joint_exact (hl : labels tag s) (ho : Ordered I s)
    (idx : ∀ v, Indexed (l v) tag (fun b => d b v) s)
    (made : ∀ v, Built T (F v) (l v) (z v))
    (code : Codes g d out) (pad : Pads u g out φ) (hn : ∀ v, n v ≤ N v)
    (all : ∀ k, k ∈ q) (hc : ∀ k, c k ∈ Set.Icc (0:ℝ) 1) (p : Asymptotic u) :
    request T tag I s code φ q h c hc 0 p ↔ p = charge (product z) (combinedAt z) h := by
  obtain ⟨Q,_,_,Λ,j,b,y,e,f,t,r,m⟩ :=
    joint_tracks ho code pad (grouped_tree ho idx made hn)
  have price : ∀ w, request T tag I s code φ q h c hc 0 w →
      w = charge (product z) (combinedAt z) h := by
    intro w hw
    have a := read_eq ho (recovered_inputs T code hl (le_refl |(0:ℝ)|) φ) hw f t
    have eq := coordinates T (X := fun (k : Slot n) _ => F k.1)
      (fun k i => pick F N k i ∘ y i) q all h Λ (fun _ => id)
    rw [show heights h c 0 |(0:ℝ)| = fun _ => h by funext k; simp [heights]] at a
    have ev : ∀ᶠ i in u, (fun w k => pick F N (n := n) k i (y i w)) =
        (fun w => combinedAt z i (e i w)) := by
      filter_upwards [m] with i hi
      funext w k
      change (if g : k.2.val < N k.1 then y i w k.1 ⟨k.2.val,g⟩ else 0) = _
      rw [dite_eq_left (lt_of_lt_of_le k.2.isLt (hn k.1)),hi]
      simp only [packIn,atIndex,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_left k.2.isLt]
      rfl
    exact a.symm.trans (eq.trans ((Λ.inc_congr (Raw.tap (fun _ => up h)) ev).trans
      (r.inc (Raw.tap (fun _ => up h)) (combinedAt z))))
  refine ⟨price p,fun hp => ?_⟩
  have ex : ∃ w, request T tag I s code φ q h c hc 0 w :=
    ⟨_,Q,_,_,Λ,j,b,y,f,t,rfl⟩
  obtain ⟨w,hw⟩ := ex
  rwa [hp,← price w hw]

end
end Erdos366.JointGate
