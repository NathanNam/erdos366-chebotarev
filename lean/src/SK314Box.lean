import SK309End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal
open Read366 Profile366 Fontaine93
set_option maxHeartbeats 9500000
set_option maxRecDepth 9000
set_option exponentiation.threshold 600

/-- A budgeted comparison on marked points only is enough, even
though packets are supplied in a larger Galois field. -/
theorem box314 (H :
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
      ∀ x y : F, Nonrational x y → HasPacket x y →
      ∀ A : ℤ, A ≤ -(2^60) → ∀ Z u : F, Z^2+Z+1=0 → FullPoly (A:F) u=0 →
      x/y = (1-u)/(Z-Z^2*u) →
      ∀ T : Family F, Wdata x y T → Stable x y T →
        GainLink.charge T ≤ GainLink.allowance x y + 0.051) :
    Comparison200 := by
  intro a F _ _ _ e u S hi
  dsimp only
  obtain ⟨ha,_,_,_,_,hz,hu,hne,ho⟩ := hi
  have hn := nonrational hne
  have hI := cover_imaginary hz
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  obtain ⟨T,ht,he,_⟩ := grid_maximum hn S
  rw [← he,relaxedTarget]
  have h0 : 0 ≤ tail200 a := le_max_left ..
  by_contra! hf
  obtain ⟨U,hw,hs,hg⟩ := stable_extension_excess hn ho ht (by linarith only [hf,h0])
  obtain ⟨K,_,_,_,_,_,hi',hb⟩ := packets F hI _ _ hn
  obtain ⟨V,hv,hsv,hc⟩ := family_lift K localTransport hn hw hs
  have hZ : (incl F K (fixedZ F))^2 + incl F K (fixedZ F) + 1 = 0 := by
    simpa using congrArg (incl F K) hz
  have hU : FullPoly ((-(a:ℤ):ℤ):K) (incl F K u) = 0 := by
    simpa [FullPoly,map_ofNat] using congrArg (incl F K) hu
  have hh := H K hi' _ _ (nonrational_lift K hn) hb _ hA _ _ hZ hU
    (by simp) V hv hsv
  rw [hc,allowance_lift] at hh
  unfold GainLink.charge GainLink.allowance at hh
  linarith only [hf,hg,h0,hh]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.box314
