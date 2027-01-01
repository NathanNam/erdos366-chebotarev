import DC12Bounds

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}
open Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.RunFactors
open Erdos366.UniformStep (pad grain log_large Separate)
variable {C L : ℝ} {k e : ℕ}
  {P : Pair β E → Fin (k+1) → List (Entry β E)} {J : List (Pair β E)}
  {R : Circles k → ℝ} {m : Circles k → ℕ}

variable {a : Fin G} {j : Fin (G^2)} {s : Fin (k+1)}
    {h : Pair β E → ℝ} {hh : ∀ i, 0 ≤ h i}

theorem entries_local (good : Good G L C e R) (hc : 0 ≤ C)
    (ok : ∀ i s, Pattern left width C (P i s)) (blank0 : ∀ i, P i 0 = []) (he : 0 < e)
    {r : Raw (size G (budget J P e k)) β E}
    (hr : r ∈ entries J P (cumulative P R) e k Fin.val a j s h hh) : Local G r.2 := by
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp mem with m|m <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  · exact pattern_local good ok (i:=i) (s:=s) hp
  · have h₁ : (i,p) ∈ active P (cumulative P R) e s.val := hp
    exact filler_local good hc ok blank0 he (active_mono (Nat.le_of_lt_succ s.isLt) h₁) (hh i)

/-- Indices available before the completion at level a and symbol s.
They are on earlier levels or among the remaining runs at this level. -/
def earlier (J : List (Pair β E)) (P : Pair β E → Fin (k+1) → List (Entry β E))
    (R : Circles k → ℝ) (e : ℕ) (a : Fin G) (s : Fin (k+1))
    (p : Fin (size G (budget J P e k))) :=
  owner G (budget J P e k) p < a ∨
    ∃ b ∈ active P (cumulative P R) e k, b ∉ active P (cumulative P R) e s.val ∧
      p = slot J P (cumulative P R) e k a b

theorem after_entry (all : ∀ i, i ∈ J) (he : 0 < e)
    {p : Fin (size G (budget J P e k))} (hp : earlier J P R e a s p)
    {r : Raw (size G (budget J P e k)) β E}
    (hr : r ∈ entries J P (cumulative P R) e k Fin.val a j s h hh) : r.1 < p := by
  rcases hp with l|⟨b,hb,out,eq⟩
  · exact prior_level l rfl hr
  · rw [eq]
    exact entry_before all he (Nat.le_of_lt_succ s.isLt) hb out hr

end
end Erdos366.GroupOrder
