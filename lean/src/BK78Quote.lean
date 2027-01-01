import BK78Tree
import BK78Code

namespace Erdos366.RecursiveGate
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate
open Erdos366.RawPacket Erdos366.DigitMotion

variable {F : Type} [Field F] [Fintype F] {n N : ℕ} {I J B C : Sector}
    {β γ ρ : Type} [Fintype β] [Fintype γ] [Fintype ρ]

variable {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {tag : β → Sector} {m : β → ℕ} {s : Tree β Unit}
    {g : ∀ b, A b → (ι → ℤ)} {readout : ∀ b, (ι → ℤ) → Letter F (m b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ Letter F N}
    {z : Input T F J n} {q : List (Fin n)} {h : ℝ} {c : Fin n → ℝ}

open Erdos366.VectorGate Erdos366.GuardShift Erdos366.Projection

/-- The quote at zero exists and has a single value, equal to the charge
of every actual realization. The same root coordinate may be read again. -/
theorem tree_exact {l : Layout I J n} (idx : Indexed l tag m s)
    (made : Built T F l z) (code : Codes (k := fun _ : Unit => F) g (fun b _ => m b) readout)
    (pad : Packs u g readout φ) (hn : n ≤ N)
    (all : ∀ j, j ∈ q) (hc : ∀ j, c j ∈ Set.Icc (0:ℝ) 1) (p : Asymptotic u) :
    bill T tag I s code φ hn q h c hc 0 p ↔ p = charge z.ctx z.val h := by
  obtain ⟨_,hl,ho⟩ := ordered_index idx
  obtain ⟨Q,_,_,Λ,j,b,v,d,f,t,r,e⟩ := track_tree idx made hn (match_code code pad)
  have price : ∀ w, bill T tag I s code φ hn q h c hc 0 w → w = charge z.ctx z.val h := by
    intro w hw
    have a := read_eq ho (recovered_inputs T code hl (le_refl |(0:ℝ)|) φ) hw f t
    have eq := coordinates T (X := fun (_ : Fin n) _ => F)
      (fun k i => takeSlot F hn k i ∘ v i) q all h Λ (fun _ => id)
    rw [show heights h c 0 |(0:ℝ)| = fun _ => h by funext k; simp [heights]] at a
    have ev : ∀ᶠ i in u, (fun w k => takeSlot F hn k i (v i w)) =
        (fun w => z.val i (d i w)) := by
      filter_upwards [e] with i hi
      funext w k
      rw [hi,prefix_eq]
    exact a.symm.trans (eq.trans ((Λ.inc_congr (Raw.tap (fun _ => up h)) ev).trans
      (r.inc (Raw.tap (fun _ => up h)) z.val)))
  refine ⟨price p,fun hp => ?_⟩
  have ex : ∃ w, bill T tag I s code φ hn q h c hc 0 w :=
    ⟨_,Q,_,_,Λ,j,b,v,f,t,rfl⟩
  obtain ⟨w,hw⟩ := ex
  rwa [hp,← price w hw]

end
end Erdos366.RecursiveGate
