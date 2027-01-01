import SK945End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} (c : Cut)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (y : D → ∀ j, X j → L.R j)
set_option maxHeartbeats 6000000
set_option maxRecDepth 31000

theorem feed947 [WindowLaws L] (base : Read L.series A)
    (z x : D → ∀ j, X j → L.R j)
    (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (y i j))
    (hz : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (z i j))
    (hx : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (x i j))
    (l u h w : D → ℝ) (R r₀ a b : ℝ)
    (hi : Function.Injective u) (hr : 0 < R)
    (h₀ : 0 < r₀) (ha : 0 ≤ a) (hl : ∀ i, r₀ ≤ l i)
    (hp : ∀ i, R < w i)
    (hw : ∀ i j, u i < u j → w i + R * ((Fintype.card D : ℝ) + 1) ≤ w j)
    (M : L.I → Matrix D D L.B)
    (hm : ∀ᶠ m in L.u, ∀ k i,
      (L.lab m).av (M m k i) ≤ exp (-(safe936 w R k i/L.b m)))
    (he : ∀ᶠ j in L.U, ∀ k s, z k j s = x k j s + ∑ i, L.red j (M j.1 k i) * y i j s)
    (G : D → ℝ → ℝ) (hg : ∀ i, Radial 0 (G i))
    (hb : ∀ i r, r₀ ≤ r → b ≤ G i r)
    (hs : demand944 c A x (supplied939 l u h w R r₀ a b) ≤ base) :
    demand944 c A z (supplied939 l u h w R r₀ a b) ≤
      base ⊔ demand944 c A y (raise945 G (low936 u R r₀ a) w) := by
  apply Read.le_iff.mpr
  intro W Z H
  obtain ⟨H₀,H₁⟩ := sees_sup.mp H
  have HX := ((sees944 c A x hx _ W Z).mp (H₀.mono hs)).2
  have HY := ((sees944 c A y hy _ W Z).mp H₁).2
  refine (sees944 c A z hz _ W Z).mpr ⟨H₀.assigns,fun k => ?_⟩
  let Q := raise945 G (low936 u R r₀ a) w
  have hQ (i) : Radial 0 (Q i) :=
    (hg i).sup ((radial936 u hr h₀ ha i).tilt (hr.trans (hp i)).le)
  have HM := both939 l u h w hi hr h₀ ha hl hp hw M hm Q hQ
    (fun i r e => (hb i r e).trans (le_max_left ..))
    (fun _ _ _ => (le_max_right ..).trans (le_max_right ..))
    (fun i j s => y i j (Z j s)) HY k
  refine ((HX k).add HM).congr ?_
  filter_upwards [he] with j hj
  funext q
  simp only [Pi.add_apply,transmit937,Finset.sum_apply,hj]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feed947
