import SK1431End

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


open Finset Sensor WindowPrice Real
variable {D : Type} [Fintype D]
set_option maxHeartbeats 4400000
set_option maxRecDepth 25000

def motion1432 (I : D → Band) (a b : D → ℝ) (t : ℝ) :=
  fun i => perturb909 (a i) (b i) (I i) t

theorem keys1432 (I : D → Band) (n : ℕ) :
    ∃ a b x y : D → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, (I i).lo < (I j).lo → x i < x j) ∧
      (∀ i j, (I i).hi < (I j).hi → y i < y j) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), let J := motion1432 I a b t
      (∀ i, J i ≤ I i) ∧
      (∀ g : Factor, Function.Injective
        (fun z : D × Simplex901 D (n+1) => (slot905 J g z.2.val z.1).lo)) ∧
      (∀ i j, (J i).lo < (J j).lo → x i < x j) ∧
      (∀ i j, (J i).hi < (J j).hi → y i < y j) := by
  obtain ⟨a,b,ha,hb,hs⟩ := distinct910 I (n+1)
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), let J := motion1432 I a b t
      (∀ i j, (J i).lo < (J j).lo ↔
        (I i).lo < (I j).lo ∨ (I i).lo = (I j).lo ∧ a i < a j) ∧
      (∀ i j, (J i).hi < (J j).hi ↔
        (I i).hi < (I j).hi ∨ (I i).hi = (I j).hi ∧ -b i < -b j) := by
    filter_upwards [order1431 (fun i => (I i).lo) a (fun i => (I i).pos),
      order1431 (fun i => (I i).hi) (fun i => -b i) (fun i => (I i).hi_pos),
      eventually_all.mpr fun i => (shrink909 (ha i) (hb i) (I i)).2.2] with t hx hy h
    constructor
    · intro i j
      dsimp only [motion1432]
      rw [(h i).2.1,(h j).2.1]
      exact hx i j
    · intro i j
      dsimp only [motion1432]
      rw [(h i).2.2.1,(h j).2.2.1]
      simpa only [neg_mul,upper909] using hy i j
  obtain ⟨t,h₀,h₁⟩ := (hs.and hu).exists
  obtain ⟨hl,hr⟩ := ends1431 (motion1432 I a b t) n h₀.2
  refine ⟨a,b,_,_,ha,hb,hl,hr,fun i j h => (h₁.1 i j).2 (.inl h),
    fun i j h => (h₁.2 i j).2 (.inl h),?_⟩
  filter_upwards [hs,hu] with u h k
  exact ⟨h.1,h.2,fun i j h' => (h₁.1 i j).2 ((k.1 i j).1 h'),
    fun i j h' => (h₁.2 i j).2 ((k.2 i j).1 h')⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.motion1432
#print axioms Erdos366.Skeleton.Neutral.keys1432
