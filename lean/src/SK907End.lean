import SK901End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

theorem combine907 {X : Type} [Finite X] (f g : X → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x y, f x + a*g x = f y + a*g y → f x = f y ∧ g x = g y := by
  have h (x y : X) : ∀ᶠ a in 𝓝[>] (0:ℝ),
      f x + a*g x = f y + a*g y → f x = f y ∧ g x = g y := by
    by_cases he : f x = f y
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have h₀ : 0 < a := ha
      rw [he]
      exact fun e => ⟨rfl,mul_left_cancel₀ h₀.ne' (add_left_cancel e)⟩
    have ht (i : X) : Tendsto (fun a : ℝ => f i + a*g i) (𝓝[>] 0) (𝓝 (f i)) := by
      have hu : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_mul,add_zero] using (hu.mul_const (g i)).const_add (f i)
    filter_upwards [((ht x).sub (ht y)).eventually_ne (sub_ne_zero.mpr he)] with a ha
    exact fun e => (ha (sub_eq_zero.mpr e)).elim
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (eventually_all.mpr fun x => eventually_all.mpr (h x))).exists

theorem separate907 {X D : Type} [Finite X] (f : X → D → ℝ) (s : Finset D) :
    ∃ a : D → ℝ, (∀ i, 0 < a i) ∧
      ∀ x y, (∑ i ∈ s, a i * f x i) = (∑ i ∈ s, a i * f y i) → ∀ i ∈ s, f x i = f y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => one_pos,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hb'⟩ := combine907 (fun x => ∑ i ∈ s, a i * f x i) (fun x => f x j)
    let c := fun i => if i = j then b else a i
    have hc (i : D) : 0 < c i := by unfold c;split;exact hb;exact ha i
    have ht (x : X) : (∑ i ∈ insert j s, c i * f x i) = (∑ i ∈ s, a i * f x i) + b*f x j := by
      rw [sum_insert hj,add_comm,show c j = b from ite_eq_left (show j = j from rfl)]
      exact congrArg (· + b*f x j) (sum_congr rfl fun i hi => by
        rw [show c i = a i from ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi))])
    refine ⟨c,hc,?_⟩
    intro x y hxy i hi
    rw [ht x,ht y] at hxy
    obtain ⟨h₁,h₂⟩ := hb' x y hxy
    rcases mem_insert.mp hi with rfl|h
    · exact h₂
    exact he x y h₁ i h

theorem weights907 {X D : Type} [Finite X] [Fintype D] (f : X → D → ℝ)
    (hf : Function.Injective f) :
    ∃ a : D → ℝ, (∀ i, 0 < a i) ∧ Function.Injective (fun x => ∑ i, a i * f x i) := by
  obtain ⟨a,ha,h⟩ := separate907 f univ
  exact ⟨a,ha,fun {x y} he => hf (funext fun i => h x y he i (mem_univ i))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.combine907
#print axioms Erdos366.Skeleton.Neutral.separate907
#print axioms Erdos366.Skeleton.Neutral.weights907
