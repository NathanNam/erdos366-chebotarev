import CM11Label
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

open Erdos366.MarkerGate Erdos366.RegisterGate
variable {β : Type} {D : Set ℝ} {t : ℝ}

/-- Select the actual positions by leaf, embedding and required top.
Repeating an identical window does not enlarge the union. -/
def matching (R : List (Entry β E)) (l : β) (g : Gal(E/ℚ)) (t : ℝ) :=
  R.toFinset.filter fun r => r.leaf = l ∧ r.aut = g ∧ t ≤ r.height

def bandOf (c : β → ℝ) (ε : ℝ) (r : Entry β E) :=
  physical (c r.leaf) r.lo r.hi ε

def pooled (s : Finset (Entry β E)) (c : β → ℝ) (ε : ℝ) :=
  ⋃ r ∈ s, bandOf c ε r

theorem band_ok {c : β → ℝ} (hc : ∀ l, 0 < c l) (ε : ℝ) (r : Entry β E) :
    IsBand (bandOf c ε r) :=
  isBand_Icc (mul_pos (mul_pos (hc _) r.pos) (Real.exp_pos _)) _

theorem pooled_ok {c : β → ℝ} (hc : ∀ l, 0 < c l) (ε : ℝ) (s : Finset (Entry β E)) :
    IsBand (pooled s c ε) := by
  unfold pooled
  induction s using Finset.induction_on with
  | empty => simpa using (IsBand.empty)
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (band_ok hc ε a).union ih

/-- Merge any number of pieces, including overlapping pieces. -/
theorem gather {s : Finset (Entry β E)} {c : β → ℝ} {ε : ℝ}
    (hc : ∀ l, 0 < c l) (cover : Covers p (pooled s c ε))
    {x : Ω.Val (fun _ => 𝓞 E)}
    (hx : ∀ r ∈ s, Z.RealizesProfile Ω (.full I) (rise 0 t (bandOf c ε r)) x) :
    Z.RealizesProfile Ω (.full I) (rise 0 t (pooled s c ε)) x := by
  apply ScaledModel.RealizesProfile.of_cover (s := s)
    (f := fun r => rise 0 t (bandOf c ε r)) hx
    (fun r _ => ((band_ok hc ε r).window_rise 0 t).toRadial)
    ((pooled_ok hc ε s).window_rise 0 t).toRadial
  intro u hu
  by_cases e : u ∈ pooled s c ε
  · obtain ⟨r,hr,h⟩ := Set.mem_iUnion₂.mp e
    exact ⟨r,hr,by rw [rise_of_mem _ _ e,rise_of_mem _ _ h]⟩
  · obtain ⟨_,m⟩ := cover 1 one_pos
    obtain ⟨r,hr,_⟩ := Set.mem_iUnion₂.mp m
    exact ⟨r,hr,by rw [rise_of_notMem _ _ e]; exact
      ((band_ok hc ε r).window_rise 0 t).toRadial.le hu⟩

end
end Erdos366.SplitDigits
