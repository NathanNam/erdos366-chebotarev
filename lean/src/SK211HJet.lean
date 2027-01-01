import SK211HProfiles
import X68Source
import T68Upper
import OAI.NumberTheory.Beal.SectorTap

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
variable {v : FinPlace E} {κ H u w : ℝ} {Z : ScaledModel v κ} {I : Sector}
    {g : Gal(E/ℚ)} {q N r s : ℕ} {W : World Z.series}

/-- The zero-floor arithmetic jet on one half-open cell, applied after
reducing the actual integral observation. -/
abbrev HasCell211 (Z : ScaledModel v κ) (I : Sector) (g : Gal(E/ℚ))
    (q r s : ℕ) (u w H : ℝ) (W : World Z.series) (X : W.Val (fun _ => 𝓞 E)) :=
  W.Has (arithmetic Z I (incl v) g 0 q r s (rise 0 H (Set.Ico u w)))
    (fun j ω => modO (v.resPrime.val^r) (X j ω))

/-- A full exact tap supplies the cell at every requested order. -/
theorem cellExact211 (Z : ScaledModel v κ) (I : Sector) (g : Gal(E/ℚ))
    (q r s : ℕ) (u w H : ℝ) {W : World Z.series} {X : W.Val (fun _ => 𝓞 E)}
    (hκ : 0 < κ) (hu : 0 < u) (hH : 0 ≤ H)
    (hX : W.HasTapMod (.full I) H 0 X) : HasCell211 Z I g q r s u w H W X := by
  have hb : ∀ᵐ t ∂logHaar, rise 0 H (Set.Ico u w) t ≤ H := by
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Set.Ico u w
    · rw [rise_of_mem _ _ ht,max_eq_right hH]
    · rwa [rise_of_notMem _ _ ht]
  have hle := Erdos366.Tile.upper Z I (incl v) g 0 q r s hκ
    ((isBand_Ico hu w).window_rise 0 H) hH hb
  rw [zero_add] at hle
  exact World.Has.mono (World.has_tap.mpr
    ⟨hX.typed.map (fun _ => modO (v.resPrime.val^r)),
      (hX.at_exact hX.typed).map (fun _ => modO (v.resPrime.val^r))⟩) hle

theorem cellSub211 {X Y : W.Val (fun _ => 𝓞 E)}
    (hx : HasCell211 Z I g q r s u w H W X)
    (hy : HasCell211 Z I g q r s u w H W Y) :
    HasCell211 Z I g q r s u w H W (fun j ω => X j ω - Y j ω) := by
  exact (World.Has.sub hx hy).congr (.of_forall fun _ => funext fun _ =>
    by simp only [Pi.sub_apply,map_sub])

theorem cellDiff211 {X Y : W.Val (fun _ => 𝓞 E)}
    (hx : HasCell211 Z I g q r s u w H W X)
    (hxy : HasCell211 Z I g q r s u w H W (fun j ω => X j ω - Y j ω)) :
    HasCell211 Z I g q r s u w H W Y := by
  refine World.Has.congr (cellSub211 hx hxy) (.of_forall fun i => funext fun a => ?_)
  simp only [sub_sub_cancel]

theorem cellSum211 {A : Type} [Fintype A] (X : A → W.Val (fun _ => 𝓞 E))
    (hx : ∀ i, HasCell211 Z I g q r s u w H W (X i)) :
    HasCell211 Z I g q r s u w H W (fun j ω => ∑ i, X i j ω) := by
  refine (World.has_sum (d := Finset.univ) (fun i _ => hx i)).congr ?_
  exact .of_forall fun _ => funext fun _ => by simp only [Finset.sum_apply,map_sum]

/-- No invertibility is required of the multiplier. -/
theorem cellMul211 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    {X : W.Val (fun _ => 𝓞 E)} (hx : HasCell211 Z I g q r s u w H W X) (m : 𝓞 E) :
    HasCell211 Z I g q r s u w H W (fun j ω => m * X j ω) := by
  obtain ⟨t,ht,h⟩ := Erdos366.Scale.scalars Z I (incl v) g 0 hκ hq hn le_rfl hr hs
    (isBand_Ico hu w) (lowProfile211 hu hH he)
  have hm := h.1 (modO (v.resPrime.val^r) m)
  refine (World.has_pull.mp (World.Has.mono hx hm)).2.congr ?_
  exact .of_forall fun _ => funext fun _ => (map_mul _ _ _).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.HasCell211
#print axioms Erdos366.Skeleton.Neutral.cellExact211
#print axioms Erdos366.Skeleton.Neutral.cellSub211
#print axioms Erdos366.Skeleton.Neutral.cellDiff211
#print axioms Erdos366.Skeleton.Neutral.cellSum211
#print axioms Erdos366.Skeleton.Neutral.cellMul211
