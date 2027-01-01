import CY11Arc

namespace Erdos366.UniformStep
open Erdos366.DigitLifts Erdos366.SourceCost

noncomputable section
open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField


variable {β E : Type} [Field E] [NumberField E] {G p : ℕ}
  {R : List (Entry β E)} {c : β → ℝ} {l : β} {g : Gal(E/ℚ)}

/-- Concatenate the nominal lengths starting at a. Each actual left
endpoint, modulo T, differs from the prescribed left endpoint by at
most ε/10. The last prescribed right endpoint is b. -/
def Fits (T ε : ℝ) : List (Entry β E) → ℝ → ℝ → Prop
  | [], a, b => b = a
  | r :: rs, a, b =>
    (∃ k : ℤ, |Real.log r.lo - (a+k*T)| ≤ ε/10) ∧ Fits T ε rs (a+width r) b

variable {T ε a b : ℝ}

theorem fits_total (h : Fits T ε R a b) : (R.map width).sum = b-a := by
  induction R generalizing a with
  | nil => simp only [Fits] at h; simp [h]
  | cons r rs ih =>
    rw [Fits] at h
    rw [List.map_cons,List.sum_cons,ih h.2]
    ring

theorem fits_hit (h : Fits T ε R a b) (he : 0 ≤ ε) {x : ℝ} (lo : a ≤ x) (hi : x < b) :
    ∃ (r : Entry β E) (k : ℤ), r ∈ R ∧
      Real.log r.lo - ε ≤ x + k*T ∧ x + k*T ≤ Real.log r.lo + width r + ε := by
  induction R generalizing a with
  | nil =>
    rw [Fits] at h
    exact False.elim (by linarith only [lo,hi,h])
  | cons r rs ih =>
    rw [Fits] at h
    rcases lt_or_ge x (a+width r) with hx|hx
    · obtain ⟨k,hk⟩ := h.1
      obtain ⟨u,v⟩ := abs_le.mp hk
      exact ⟨r,k,List.mem_cons_self,by linarith only [lo,v,he],by linarith only [hx,u,he]⟩
    · obtain ⟨z,k,hz,u,v⟩ := ih h.2 hx
      exact ⟨z,k,List.mem_cons_of_mem _ hz,u,v⟩

/-- A completion can be sorted in a different order for each pair.
The logged leaf factor is a common translation for that pair. -/
def Completion (T ε : ℝ) (R : List (Entry β E)) (l : β) (g : Gal(E/ℚ)) :=
  ∃ (a : ℝ) (L : List (Entry β E)), L.Perm (pieces R l g) ∧ Fits T ε L a (a+T)

theorem completion (hp : 0 < Real.log p) (he : 0 ≤ ε) (pos : ∀ i, 0 < c i)
    (h : Completion (Real.log p) ε R l g) :
    nominal R l g = Real.log p ∧ CoversCircle p R c ε l g := by
  obtain ⟨a,L,perm,fit⟩ := h
  refine ⟨?_,?_⟩
  · rw [piece_total, ← (perm.map width).sum_eq, fits_total fit]
    ring
  intro x
  obtain ⟨n,hn,h'⟩ := period_translate hp a (x - Real.log (c l))
  obtain ⟨r,k,m,u,v⟩ := fits_hit fit he hn h'
  obtain ⟨hr,hl,hg⟩ := piece_mem.mp (perm.mem_iff.mp m)
  refine ⟨n+k,r,hr,hl,hg,?_⟩
  rw [(log_edges pos r ε).1,(log_edges pos r ε).2,hl,Int.cast_add]
  constructor <;> linarith only [u,v]

end
end Erdos366.UniformStep
