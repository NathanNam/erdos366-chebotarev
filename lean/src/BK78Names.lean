import BK78Tags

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

variable {β γ ρ δ : Type} {I B : Sector} {n : ℕ}

theorem information (f : β → γ) (s : Tree β δ) (tag : γ → Sector) (I : Sector) :
    rootSector (rename f s) = rootSector s ∧
    (labels tag (rename f s) ↔ labels (tag ∘ f) s) ∧
    (Ordered I (rename f s) ↔ Ordered I s) := by
  induction s with
  | leaf => exact ⟨rfl,Iff.rfl,Iff.rfl⟩
  | node J d l r a b =>
    refine ⟨rfl,and_congr a.2.1 b.2.1,?_⟩
    simp only [rename,Ordered,a.1,b.1,a.2.2,b.2.2]

theorem ordered_index {l : Layout I B n} {tag : β → Sector} {m : β → ℕ}
    {s : Tree β Unit} (a : Indexed l tag m s) :
    rootSector s = B ∧ labels tag s ∧ Ordered I s := by
  induction a with
  | tip _ _ h => exact ⟨rfl,rfl,h⟩
  | @fork B C J n j a l r β γ ρ _ _ tag m s t e p q x y =>
    have h := information (left e) s tag I
    have k := information (right e) t tag I
    refine ⟨rfl,⟨h.2.1.mpr x.2.1,k.2.1.mpr y.2.1⟩,j,?_,h.2.2.mpr x.2.2,k.2.2.mpr y.2.2⟩
    rwa [h.1,k.1,x.1,y.1]

theorem rename_run {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {W : World T} {m : δ → ∀ i, G i →+ G i →+ G i} {v : W.Val G}
    {P : Sector → W.Val G → W.Val G → Prop} {s : Tree β δ} (f : β → γ)
    (x : γ → W.Val G) (h : Run W m (x ∘ f) P s v) :
    Run W m x P (rename f s) v := by
  induction s generalizing v with
  | leaf => exact h
  | node _ _ _ _ a b =>
    obtain ⟨u,w,l,r,t⟩ := h
    exact ⟨u,w,a l,b r,t⟩

end
end Erdos366.RecursiveGate
