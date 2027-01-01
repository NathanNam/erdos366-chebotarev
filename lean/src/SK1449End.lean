import SK1448End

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


open SectorTap
open scoped NumberField
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {c : Cut} {d : ℝ}

variable {X J : Type} [Finite X] [Nonempty X] [Finite J] {A : Env X}
set_option maxHeartbeats 5900000


open WindowPrice
theorem both1449 (f : X → J → 𝓞 ℚ) (hf : A.Typed c.I f)
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (g : Factor)
      {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u),
      let Y := residues1448 L A c (H/g.val) f (fun _ => m)
      let Z := residues1448 L A c (H/g.val) f (seq u)
      Y.UB Z (Asymptotic.const u (ε/g.val)) ∧ Z.UB Y (Asymptotic.const u (ε/g.val)) := by
  obtain ⟨N,R,h⟩ := transfer1448 f hf
  obtain ⟨ℓ,hℓ,hf₀⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((fee_tendsto N H (c.I.hi - c.I.lo) R).eventually
      (ge_mem_nhds (half_pos he)))).exists
  obtain ⟨s,hs,hc⟩ := h ℓ hℓ
  filter_upwards [inj1447 hs] with m hm
  intro _ g ι u _ L
  have hd := hc (H/g.val) (div_nonneg hH g.property.le) L
  have hb : 2 * fee N (H/g.val) (c.I.hi - c.I.lo) R ℓ ≤ ε/g.val := by
    rw [show 2 * fee N (H/g.val) (c.I.hi - c.I.lo) R ℓ =
        (2 * fee N H (c.I.hi - c.I.lo) R ℓ)/g.val by unfold SectorTap.fee;ring]
    exact div_le_div_of_nonneg_right (by linarith only [hf₀]) g.property.le
  have hx := seq_tendsto (u:=u) |>.eventually (inj1447 hs)
  exact ⟨(hd (seq u) (fun _ => m) hx).weaken (Asymptotic.const_le.mpr hb),
    (hd (fun _ => m) (seq u) (.of_forall fun _ => hm)).weaken (Asymptotic.const_le.mpr hb)⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.both1449
