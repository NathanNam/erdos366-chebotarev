import SK972End
import SK973End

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
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} (c : Cut) (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000

variable {J : Type} [Fintype J] (f n : D → ∀ j, X j → L.R j)
    (e : D → J → L.I → L.B) (y : D → J → ∀ j, X j → L.R j)

def clean976 (i : D) (j : L.ι) (z : X j) := f i j z + n i j z

def input976 (i : D) (j : L.ι) (z : X j) :=
  clean976 f n i j z + ∑ s, L.red j (e i s j.1) * y i s j z

omit [Fintype D] in
theorem typed976 (hf : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (f i j))
    (hn : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (n i j))
    (hy : ∀ i s, ∀ᶠ j in L.U, (A j).Typed c.I (y i s j)) :
    ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (input976 f n e y i j) := by
  intro i
  filter_upwards [hf i,hn i,eventually_all.mpr (hy i)] with j a b g
  intro u v huv
  unfold input976 clean976
  rw [a huv,b huv]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => by rw [g r huv])

variable [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (base : Read L.series A)

theorem supply976 [WindowLaws L]
    (l u h w : D → ℝ) (R r₀ a b t : ℝ)
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ a) (hl : ∀ i, r₀ ≤ l i) (hu : ∀ i, 0 < u i)
    (ht : a + R * Fintype.card D / r₀ ≤ t) (hh : ∀ i, t ≤ h i)
    (hf : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (f i j))
    (hn : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (n i j))
    (hy : ∀ i s, ∀ᶠ j in L.U, (A j).Typed c.I (y i s j))
    (d : D → J → ℝ) (hd : ∀ i s, 0 < d i s) (hp : ∀ i s, (h i-t)*u i ≤ d i s)
    (he : ∀ i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e i s m) ≤ exp (-(d i s/L.b m)))
    (hft : ∀ i, Read.tap (up t) (f i) ≤ base)
    (hnt : ∀ i, Read.tap (up (h i)) (n i) ≤ base)
    (hyt : ∀ i s, Read.tap (up t) (y i s) ≤ base)
    (hw : demand944 c A f (fun i => rise 0 (h i) (Set.Ico (l i) (u i))) ≤ base) :
    demand944 c A (input976 f n e y) (supplied939 l u h w R r₀ a b) ≤ base := by
  have ht' := (add_nonneg ha (show 0 ≤ R * Fintype.card D / r₀ by positivity)).trans ht
  obtain ⟨hg,hgt,hgw⟩ := noise973 c A base l u h ht' (fun i => h₀.trans_le (hl i)) hh
    f n (clean976 f n) hf hn (fun _ => .of_forall fun _ _ => rfl) hft hnt hw
  exact live972 c A base l u h w R r₀ a b t hr h₀ ha hl hu ht
    (input976 f n e y) (clean976 f n) y (typed976 c A f n e y hf hn hy) hg hy d hd hp
    e he (fun _ => .of_forall fun _ _ => rfl) hgt hyt hgw

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clean976
#print axioms Erdos366.Skeleton.Neutral.input976
#print axioms Erdos366.Skeleton.Neutral.typed976
#print axioms Erdos366.Skeleton.Neutral.supply976
