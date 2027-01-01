import SK199Residue
import SK199UltraPole
import DMapRows
import SK183ScalarRun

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


open Global366.SymStep Erdos366.Skeleton.ShortRows
open Global366.GainLink Global366.GainLink.Packet
open Erdos366.DMap
variable (p : Nat.Primes) (v : PPlace E p.val)
  (σ g : Gal(E/ℚ))

def lambda199 : Quad E :=
  ⟨σ (g.symm x),σ (g.symm y),σ (g.symm d.form.c),σ (g.symm d.form.d)⟩

def resonantPair199 :=
  mapFour199 (algebraMap E v.place.Completion) (lambda199 d σ g)

def poleBox199 (a : ℕ) (U : Quad v.place.Completion) : Prop :=
  ‖(p.val:v.place.Completion)^a * U.a‖ ≤ 1 ∧ ‖U.b‖ ≤ 1 ∧
  ‖(p.val:v.place.Completion)^a * U.c‖ ≤ 1 ∧ ‖U.d‖ ≤ 1

omit [IsGalois ℚ E] in
theorem lambdaEntry199 {u : ℝ} (hu : 0 < u) (i j : Fin (n+1))
    (hi : 0 < orders d none g u i) :
    let Q := resonantPair199 d p v σ g
    entry n i.val j.val Q.a Q.b Q.c Q.d =
      algebraMap E v.place.Completion (σ (d.rows.finalRows g u (.inl i) (.inl j))) := by
  dsimp only
  rw [d.form.leading g u hu i hi j]
  exact ((congrArg (algebraMap E v.place.Completion)
    (entry_map σ.toRingHom n i.val j.val (g.symm x) (g.symm y)
      (g.symm d.form.c) (g.symm d.form.d))).trans (entry_map _ _ _ _ _ _ _ _)).symm

omit [IsGalois ℚ E] in
theorem lambdaLift199 (z : E) (U : Quad E) {u : ℝ} (hu : 0 < u)
    (hQ : ∀ g : Gal(E/ℚ),
      ‖algebraMap E v.val.place.Completion (g x)‖ ≤ 1 ∧
      ‖algebraMap E v.val.place.Completion (g y)‖ ≤ 1 ∧
      ‖algebraMap E v.val.place.Completion (g d.form.c)‖ ≤ 1 ∧
      ‖algebraMap E v.val.place.Completion (g d.form.d)‖ ≤ 1)
    (hz : v.val.abv z ≤ (p.val:ℝ) ^ (offsetOrder E n g u))
    (V : Quad v.place.Completion)
    (hV : mapFour199 (algebraMap E v.place.Completion) U =
      compose199 V (resonantPair199 d p v σ g))
    (hB : poleBox199 p v (markOrder E g u) V) (i : Fin (n+1)) :
    let A := algebraMap E v.place.Completion
    let q := orders d none g u
    ∃ w : Fin (n+1) → v.place.Completion, (∀ l, ‖w l‖ ≤ 1) ∧
      ∀ j : Fin (n+1), ‖A (lift199 n z U i j) - ∑ l : Fin (n+1),
        (if q l = 0 then 0 else w l * A (σ (d.rows.finalRows g u (.inl l) (.inl j))) /
          (p.val : v.place.Completion)^(q l))‖ ≤ 1 := by
  let A := algebraMap E v.place.Completion
  have hp : (p.val : v.place.Completion) ≠ 0 := by
    rw [← map_natCast A]
    exact (map_ne_zero A).mpr (by exact_mod_cast p.property.ne_zero)
  have hsc : ‖(p.val:v.place.Completion)^(offsetOrder E n g u) * A z‖ ≤ 1 := by
    obtain ⟨r,hr,he⟩ := scalarPole183 p v z _ hz
    change r / _ = A z at he
    rw [← he,mul_div_cancel₀ _ (pow_ne_zero _ hp)]
    exact hr
  dsimp only
  simp only [liftMap199,hV]
  apply liftMatch199 (NormedField.toAbsoluteValue v.place.Completion)
    IsUltrametricDist.isNonarchimedean_norm _ hp (A z) V (resonantPair199 d p v σ g)
    (orders d none g u) (fun l j => A (σ (d.rows.finalRows g u (.inl l) (.inl j)))) i
  · intro l
    exact ultraPole199 v.val p.val (offsetOrder E n g u) (markOrder E g u) i l hsc
      hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  · intro l _ j
    obtain ⟨ha,hb,hc,hd⟩ := hQ (σ * g⁻¹)
    have hh := ultraCompletion199 v.val l j zero_le_one zero_le_one ha hb hc hd
    rw [one_pow,one_pow,one_mul] at hh
    exact hh
  intro l hl j
  exact lambdaEntry199 d p v σ g hu l j hl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lambda199
#print axioms Erdos366.Skeleton.Neutral.resonantPair199
#print axioms Erdos366.Skeleton.Neutral.poleBox199
#print axioms Erdos366.Skeleton.Neutral.lambdaEntry199
#print axioms Erdos366.Skeleton.Neutral.lambdaLift199
