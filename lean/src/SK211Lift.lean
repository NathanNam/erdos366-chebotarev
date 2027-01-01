import SK211Window
import SK211High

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


open OAI.NumberTheory.Beal.Profile
open Erdos366.Rho Erdos366.SplitDigits

/-- Supply the observed pole row from the arithmetic jet at the original
cell and its exact floor tap. The Frobenius in the transfer cancels
the inverse Frobenius in the source label. -/
theorem lift211 {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
    {X : Type} [Finite X] {A : Env X} (x : X → 𝓞 E) (hx : A.Typed I x)
    (σ : Gal(E/ℚ)) (D : Band) {a z u w : ℝ} {q N r s : ℕ}
    (hκ : 0 < κ) (hv : v.abv (discr E) = 1) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (ha : 0 ≤ a) (hz : 0 ≤ z) (hu : 0 < u)
    (hl : u ≤ D.lo / v.resPrime.val) (hh : D.hi / v.resPrime.val ≤ w)
    (hcost : (q:ℝ)*Real.log v.resPrime.val ≤ z * D.lo)
    (hf : D.hi*a + (q:ℝ)*Real.log v.resPrime.val ≤ Erdos366.Rho.top v.resPrime N r s)
    (he : w*(a+z) ≤ Erdos366.Rho.top v.resPrime N r s)
    {W : World Z.series} {y : W.Val (fun _ => X)} (hA : W.Assigns (fun _ => A) y)
    (ht : W.HasTapMod (.full I) a 0 (fun j ω => x (y j ω)))
    (hp : W.Has (arithmetic Z I (incl v) ((frob v)⁻¹ * σ) 0 q r s
      (rise 0 (a+z) (Set.Ico u w)))
      (fun j ω => modO (v.resPrime.val^r) (x (y j ω)))) :
    Z.RealizesProfile W (.full I)
      ((D.scale κ hκ).lid 0 a (κ * q * Real.log v.resPrime.val))
      (fun j ω => σ • x (y j ω)) := by
  have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) q)
    (Real.log_nonneg (show 1 ≤ (v.resPrime.val : ℝ) by exact_mod_cast v.resPrime.property.one_le))
  have hm := highFloor211 Z I ((frob v)⁻¹ * σ) D hκ hv hq hn hr hs ha hz hu hl hh hcost hf he
  rw [mul_inv_cancel_left] at hm
  refine windowHigh211 Z I x hx σ D hκ hn (by omega) hs (highProfile211 D ha hc hf).1
    hA (World.Has.mono ?_ hm)
  refine World.has_sup.mpr ⟨hp,World.has_tap.mpr ⟨hp.typed,?_⟩⟩
  exact (ht.at_exact ht.typed).map (fun _ z => modO (v.resPrime.val^r) z)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift211
