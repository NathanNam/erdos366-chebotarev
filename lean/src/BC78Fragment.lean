import BB78Pieces

namespace Erdos366.GateExpansion
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {a b x y z : W.Val G}
theorem mask_plus (j : J ≤ I) (h : Masked W I J H x) (k : Masked W I J H y) :
    Masked W I J H (x+y) := by
  obtain ⟨d,p⟩ := h
  obtain ⟨e,q⟩ := k
  refine ⟨min d e,?_⟩
  exact (p.mono (both_lower j (fun _ _ => by simpa only [temp_up] using min_le_left d e)
    (fun _ _ => le_rfl))).add (q.mono (both_lower j
      (fun _ _ => by simpa only [temp_up] using min_le_right d e) (fun _ _ => le_rfl)))

theorem mask_minus (j : J ≤ I) (h : Masked W I J H x) (k : Masked W I J H y) :
    Masked W I J H (x-y) := by
  obtain ⟨e,q⟩ := k
  rw [sub_eq_add_neg]
  exact mask_plus j h ⟨e,q.neg⟩

theorem mask_sum {A : Type} (j : J ≤ I) (f : A → W.Val G) (L : List A)
    (h : ∀ i ∈ L, Masked W I J H (f i)) : Masked W I J H (L.map f).sum := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    exact mask_plus j (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem fragment_plus (j : J ≤ I) (p : Fragment W I J a x) (q : Fragment W I J b y) :
    Fragment W I J (a+b) (x+y) := by
  refine ⟨p.1.add q.1,fun h => ?_⟩
  rw [show a+b-(x+y)=(a-x)+(b-y) by abel]
  exact mask_plus j (H := h) (p.2 h) (q.2 h)

theorem fragment_sum {A : Type} (j : J ≤ I) (f g : A → W.Val G) (L : List A)
    (h : ∀ i ∈ L, Fragment W I J (f i) (g i)) :
    Fragment W I J (L.map f).sum (L.map g).sum := by
  induction L with
  | nil =>
    have e : W.Has (Probe.tap 0 : Probe T J G) 0 := World.has_zero
    exact ⟨by simp only [List.map_nil,List.sum_nil];exact e.typed,fun _ => ⟨0,by simp⟩⟩
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact fragment_plus j (h a List.mem_cons_self)
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- Only one mask of the raw difference is required at the height being spent. -/
theorem transfer (j : J ≤ I) (p : Fragment W I J a x) (q : Fragment W I J b y)
    (k : Masked W I J H (a-b)) : W.At (up H) (x-y) := by
  have m := mask_plus j (mask_minus j k (p.2 H)) (q.2 H)
  rw [show a-b-(a-x)+(b-y)=x-y by abel] at m
  obtain ⟨d,e⟩ := m
  exact on_piece j (p.1.sub q.1) e

end
end Erdos366.GateExpansion
