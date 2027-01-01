import SK1560Raise
import SK213End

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
variable {a : ℝ} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y}

theorem noise1560 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    (ha : 0 ≤ a) (p : ℕ) (hp : ¬v.resPrime.val ∣ p)
    (R : Read Z.series (fun _ => A)) (S : Read Z.series (fun _ => B))
    (U : X → 𝓞 E) (z : Y → 𝓞 E) (hU : A.Typed I U) (hz : B.Typed I z)
    (hb : Read.tap (up a) (fun _ => z) ≤ S)
    (hx : (arithmetic Z I (incl v) g 0 q r s (rise 0 H (Set.Ico u w))).read
      (fun _ y => modO (v.resPrime.val^r) (U y)) ≤ R) :
    ((arithmetic Z I (incl v) g a q r s (rise 0 (H-a) (Set.Ico u w))).read
      (fun _ y => modO (v.resPrime.val^r) (z y)) : Read Z.series (fun _ => B)).right
        (fun _ => A) ≤ prior213 R S ⊔ Read.tap (up H) (fun _ => plus213 U z p) := by
  have hunit (b : PPlace E v.resPrime.val) : b.val.abv ((p : 𝓞 E) : E) = 1 := by
    rw [FinPlace.abv_eq_one_iff, FinPlace.natCast_mem,b.property]
    exact hp
  have tU : A.Typed I (fun y => modO (v.resPrime.val^r) (U y)) :=
    fun _ _ e => congrArg _ (hU e)
  have tz : B.Typed I (fun y => modO (v.resPrime.val^r) (z y)) :=
    fun _ _ e => congrArg _ (hz e)
  refine Read.le_iff.mpr fun V y hy => World.sees_right.mpr ⟨hy.assigns,?_⟩
  obtain ⟨hold,hsum⟩ := World.sees_sup.mp hy
  obtain ⟨hu₀,hz₀⟩ := World.sees_prod.mp hold
  refine (World.sees_read (.of_forall fun _ => tz)).mpr ⟨hz₀.assigns,?_⟩
  have hxt := ((World.sees_read (.of_forall fun _ => tU)).mp (hu₀.mono hx)).2
  have ht := (World.sees_tap.mp (hz₀.mono hb)).2
  refine raised1560 hκ hq hn hr hs hu hH he ha (X := fun j ω => z (y j ω).2) ?_ ht
  refine difference1560 hκ hq hn hr hs hu hH he (p : 𝓞 E) hunit
    (X := fun j ω => U (y j ω).1) hxt ?_
  have htype := (hu₀.assigns.typed (.of_forall fun _ => hU)).map₂
    (hz₀.assigns.typed (.of_forall fun _ => hz)) (fun _ x y => x + (p : 𝓞 E)*y)
  exact (World.hasTapMod_iff_at htype (hy.assigns.zero.map (fun _ => plus213 U z p))).mpr
    (World.sees_tap.mp hsum).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noise1560
