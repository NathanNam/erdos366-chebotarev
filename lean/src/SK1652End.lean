import SK1652Line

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


open Set OAI.NumberTheory.Beal.Profile Erdos366.Rho Erdos366.Sep Erdos366.Raise
open OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic
open scoped NumberField
set_option maxHeartbeats 670000
set_option maxRecDepth 9500

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) {D : Z.ι → Type}
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {A : ∀ i, Env (D i)}
    {b : Set ℝ} {X H h w : ℝ} (d₀ : ℝ)

theorem jet1652 (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    {S₀ I : Sector} (hS : S₀ ≤ I) (c₀ : ℝ) {a L₀ m n₀ : ℕ}
    (hκ : 0 < κ) (hm : L₀ < m) (hn : 1 ≤ n₀) (hL : 0 < L₀) (hl : a+n₀-1 ≤ L₀)
    (hb : IsBand b) (hh : 0 ≤ h) (hw : h ≤ w) (hwH : w ≤ H)
    (hT : Admissible b (Erdos366.Rho.top v.resPrime n₀ L₀ m) (rise 0 (d₀+H) b))
    {z : ∀ i, D i → ModO E (v.resPrime.val^L₀)} (hz : ∀ᶠ i in Z.U, (A i).Typed I (z i)) :
    let R : ℝ → Read Z.series A := fun x =>
      ((arithmetic Z S₀ ι σ 0 a L₀ m (rise 0 x b)).focus I (up c₀)).read z
    let δ := (w-h)/2
    let t := d₀ + H/2
    Segment Z (1/2) (R (d₀+w)) (R (d₀+(H-h))) (R (t+δ)) ∧
    (∀ θ ∈ Icc (0:ℝ) 1, Segment Z θ (R t) (R (t+δ)) (R (t+θ*δ))) ∧
    (∀ u ∈ Icc (0:ℝ) δ, ∀ r ∈ Icc (0:ℝ) δ, ∀ θ ∈ Icc (0:ℝ) 1,
      Segment Z θ (R (t+u)) (R (t+r)) (R (t+((1-θ)*u+θ*r)))) ∧
    ∀ g : ℕ, 0 < g → Segment Z (1/(g:ℝ)^2) (R t) (R (t+δ)) (R (t+δ/(g:ℝ)^2)) := by
  intro R
  apply interpolate1652 Z d₀ hh hw hwH R
  intro x hx y hy θ
  have ax := lower1652 hx hT
  have ay := lower1652 hy hT
  have seg := Segment.jet (Z:=Z) (θ:=θ) (a:=0) (x:=x) (y:=y) (j:=a)
    ι σ hS c₀ hκ hm hn hL hl hb (by simpa only [sub_zero] using ax)
    (by simpa only [sub_zero] using ay) hz
  simpa only [sub_zero] using seg

theorem localTap1652 {Y : Z.ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {S₀ I : Sector} (hS : S₀ ≤ I) (c₀ : ℝ)
    (hh : 0 ≤ h) (hw : h ≤ w) (hwH : w ≤ H)
    {z : ∀ i, D i → Y i} (hz : ∀ᶠ i in Z.U, (A i).Typed I (z i)) :
    let R : ℝ → Read Z.series A := fun x => (Probe.mask (I := I) S₀ (up c₀) (up x)).read z
    let δ := (w-h)/2
    let t := d₀ + H/2
    Segment Z (1/2) (R (d₀+w)) (R (d₀+(H-h))) (R (t+δ)) ∧
    (∀ θ ∈ Icc (0:ℝ) 1, Segment Z θ (R t) (R (t+δ)) (R (t+θ*δ))) ∧
    (∀ u ∈ Icc (0:ℝ) δ, ∀ r ∈ Icc (0:ℝ) δ, ∀ θ ∈ Icc (0:ℝ) 1,
      Segment Z θ (R (t+u)) (R (t+r)) (R (t+((1-θ)*u+θ*r)))) ∧
    ∀ g : ℕ, 0 < g → Segment Z (1/(g:ℝ)^2) (R t) (R (t+δ)) (R (t+δ/(g:ℝ)^2)) := by
  intro R
  apply interpolate1652 Z d₀ hh hw hwH R
  intro x _ y _ θ
  exact Segment.localTap hS hz c₀ x y

theorem tap1652 {Y : Z.ι → Type} (A₀ : ∀ i, Env (D i))
    (hh : 0 ≤ h) (hw : h ≤ w) (hwH : w ≤ H) (z : ∀ i, D i → Y i) :
    let R : ℝ → Read Z.series A₀ := fun x => Read.tap (up x) z
    let δ := (w-h)/2
    let t := d₀ + H/2
    Segment Z (1/2) (R (d₀+w)) (R (d₀+(H-h))) (R (t+δ)) ∧
    (∀ θ ∈ Icc (0:ℝ) 1, Segment Z θ (R t) (R (t+δ)) (R (t+θ*δ))) ∧
    (∀ u ∈ Icc (0:ℝ) δ, ∀ r ∈ Icc (0:ℝ) δ, ∀ θ ∈ Icc (0:ℝ) 1,
      Segment Z θ (R (t+u)) (R (t+r)) (R (t+((1-θ)*u+θ*r)))) ∧
    ∀ g : ℕ, 0 < g → Segment Z (1/(g:ℝ)^2) (R t) (R (t+δ)) (R (t+δ/(g:ℝ)^2)) := by
  intro R
  apply interpolate1652 Z d₀ hh hw hwH R
  intro x _ y _ θ
  exact Segment.tap z x y

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.jet1652
#print axioms Erdos366.Skeleton.Neutral.localTap1652
#print axioms Erdos366.Skeleton.Neutral.tap1652
