import SK1555Inverse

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


open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Finset
variable {v : FinPlace E} {κ H u w : ℝ} {Z : ScaledModel v κ} {I : Sector}
    {g : Gal(E/ℚ)} {q N r s : ℕ} {W : World Z.series}

theorem recover1555 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    (D : 𝓞 E) (huD : ∀ a : PPlace E v.resPrime.val, a.val.abv (D:E) = 1)
    {X : W.Val (fun _ => 𝓞 E)}
    (hx : HasCell211 Z I g q r s u w H W (fun j ω => D * X j ω)) :
    HasCell211 Z I g q r s u w H W X := by
  obtain ⟨m,hm⟩ := inverse1555 v.resPrime.property D huD r
  refine World.Has.congr (cellMul211 hκ hq hn hr hs hu hH he hx m)
    (.of_forall fun j => funext fun ω => ?_)
  change modO (v.resPrime.val^r) (m * (D * X j ω)) = modO (v.resPrime.val^r) (X j ω)
  rw [← mul_assoc, map_mul,hm,one_mul]

theorem weighted1555 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    {A : Type} (F : Finset A) (m : A → 𝓞 E) (X : A → W.Val (fun _ => 𝓞 E))
    (hx : ∀ a ∈ F, HasCell211 Z I g q r s u w H W (X a)) :
    HasCell211 Z I g q r s u w H W (fun j ω => ∑ a ∈ F, m a * X a j ω) := by
  refine (World.has_sum (d := F) (fun a ha =>
    cellMul211 hκ hq hn hr hs hu hH he (hx a ha) (m a))).congr ?_
  exact .of_forall fun _ => funext fun _ => by simp only [Finset.sum_apply,map_sum]

theorem supply1555 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    {A B : Type} [Fintype A] (D : 𝓞 E)
    (huD : ∀ a : PPlace E v.resPrime.val, a.val.abv (D:E) = 1)
    (T : W.Val (fun _ => 𝓞 E)) (m : A → 𝓞 E) (X : A → W.Val (fun _ => 𝓞 E))
    (F : Finset B) (n : B → 𝓞 E) (Y : B → W.Val (fun _ => 𝓞 E))
    (hx : ∀ a, HasCell211 Z I g q r s u w H W (X a))
    (hy : ∀ b ∈ F, HasCell211 Z I g q r s u w H W (Y b))
    (ht : ∀ j ω, D * T j ω = (∑ a, m a * X a j ω) + ∑ b ∈ F, n b * Y b j ω) :
    HasCell211 Z I g q r s u w H W T := by
  apply recover1555 hκ hq hn hr hs hu hH he D huD
  have h₁ := weighted1555 hκ hq hn hr hs hu hH he univ m X (fun a _ => hx a)
  have h₂ := weighted1555 hκ hq hn hr hs hu hH he F n Y hy
  refine (World.Has.add h₁ h₂).congr (.of_forall fun j => funext fun ω => ?_)
  simp only [Pi.add_apply,ht,map_add]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover1555
#print axioms Erdos366.Skeleton.Neutral.weighted1555
#print axioms Erdos366.Skeleton.Neutral.supply1555
