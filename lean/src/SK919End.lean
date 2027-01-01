import SK918End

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


open Finset Sensor WindowPrice Erdos366.Chain
variable {D X I : Type} [Fintype D] [Fintype X] {n : ℕ} (k : Fin (n+1))
local notation "U" => Column911 D n
set_option maxHeartbeats 8300000
set_option maxRecDepth 32000

def prefix919 (p q : U → ℝ) :=
  ∑ c : U, if c.2.val c.1 < n-k.val then zeroCost914 (p c) (q c) else 0

theorem subtotal919 (p q : U → ℝ) :
    prefix919 k p q = ∑ c : Missing917 D k, zeroCost914 (p c.val) (q c.val) := by
  rw [prefix919,← sum_filter]
  exact sum_subtype _ (fun c => (mem_filter.trans (and_iff_right (mem_univ c))))
    (fun c : U => zeroCost914 (p c) (q c))

theorem padded919 (e : U → I) (l h p q : U → ℝ) (x : X → U → ℂ)
    (hi : Function.Injective h) (hp : ∀ c, q c < p c)
    (hz : ∀ a (c : Missing917 D k), x a c.val = 0)
    (C : Shell901 D k.val → ℝ)
    (hlive : ∀ z : Shell901 D k.val, feasible918 (e ∘ column917 k z) (l ∘ column917 k z)
      (h ∘ column917 k z) (p ∘ column917 k z) (q ∘ column917 k z)
      (fun a => x a ∘ column917 k z) (C z)) :
    feasible918 e l h p q x (prefix919 k p q + ∑ z, C z) := by
  refine physical918 e l h p q x (divide917 k) hi (prefix919 k p q) C ?_ hlive
  have he : Function.Injective (fun c : Missing917 D k => h c.val) :=
    hi.comp Subtype.val_injective
  obtain ⟨w,we,wg,wL,wU,wl,hw⟩ := zero916 (X:=X)
    (fun c : Missing917 D k => e c.val) (fun c => l c.val) (fun c => h c.val)
    (fun c => p c.val) (fun c => q c.val) he (fun c => hp c.val)
  refine ⟨w,we,wg,wL,wU,wl,?_⟩
  have hx : (fun (a : X) (c : Missing917 D k) => x a ((divide917 k) (.inl c))) =
      (fun _ : X => (0 : Missing917 D k → ℂ)) := funext fun a => funext fun c => hz a c
  rw [hx,subtotal919]
  exact hw.le

theorem fees919 (J : D → Band) (g : Factor) (t : ℝ) (ω : D → ℝ) :
    (∑ k : Fin (n+1), prefix919 k (fun c => ω c.1 / edge912 J g t c k.val)
      (fun c => ω c.1 / edge912 J g t c (k.val+1))) = extras914 J g n ω t := by
  unfold prefix919 extras914
  rw [sum_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefix919
#print axioms Erdos366.Skeleton.Neutral.subtotal919
#print axioms Erdos366.Skeleton.Neutral.padded919
#print axioms Erdos366.Skeleton.Neutral.fees919
