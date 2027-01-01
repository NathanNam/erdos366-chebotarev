import SK1652End
import SK1678End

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


open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open scoped NumberField
set_option maxHeartbeats 950000
variable {v : FinPlace E} {κ a h w H : ℝ} (Z : ScaledModel v κ)
    {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Env Ω}

omit [IsGalois ℚ E] in
theorem mixed1708 {S T U : Read Z.series (fun _ => A)} (seg : Segment Z (1/2) S T U) :
    Read.Interp (1/2) S T U := by
  have r := (joint_rectangles (Z:=Z) (U:=({()} : Finset Unit))
    (R₀:=fun _ => S) (R₁:=fun _ => T) (Rm:=fun _ => U)
    ⊥ (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Icc 0 1) (fun _ _ => seg)).1
  simpa using r

theorem jet1708 (I : Sector) (g : Gal(E/ℚ)) (D : Band) {q N r s : ℕ}
    (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N) (hr : q+N-1 ≤ r) (hs : r < s)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hw : h ≤ w) (hwH : w ≤ H)
    (he : D.hi*(a+H) ≤ Erdos366.Rho.top v.resPrime N r s)
    (X : Ω → ModO E (v.resPrime.val^r)) (ht : A.Typed I X) :
    let R : ℝ → Read Z.series (fun _ => A) := fun t =>
      (arithmetic Z I (incl v) g 0 q r s (D.up 0 t)).read (fun _ => X)
    let δ := (w-h)/2
    let b := a+H/2
    Read.Interp (1/2) (R (a+w)) (R (a+(H-h))) (R (b+δ)) ∧
    ∀ u ∈ Set.Icc (0:ℝ) δ, ∀ t ∈ Set.Icc (0:ℝ) δ, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (R (b+u)) (R (b+t)) (R (b+((1-θ)*u+θ*t))) := by
  have ht' := add_nonneg ha (hh.trans (hw.trans hwH))
  have rr := jet1652 (A:=fun _ => A) (z:=fun _ => X) Z a (incl v) g (le_refl I) 0
    hκ hs hn (by omega : 0 < r) hr D.isBand hh hw hwH (lowProfile211 D.pos ht' he)
    (Eventually.of_forall fun _ => ht)
  dsimp only at rr ⊢
  simp only [Probe.focus_self] at rr
  exact ⟨mixed1708 Z rr.1,rr.2.2.1⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixed1708
#print axioms Erdos366.Skeleton.Neutral.jet1708
