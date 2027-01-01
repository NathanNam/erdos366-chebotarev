import LevelPermField

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

variable [IsGalois ℚ K] {T : Slots K M}
  {n j m a z : ℕ} {x y : K} {C B H : ℝ}

/-- Use the actual bound on the multiplicity of a nonzero label. -/
def rateWith (b : ℕ) (C : ℝ) (a z : ℕ) := C + Sink.Exterior.charge b z * a

theorem stage_family_with {b : ℕ} (hf : (Reflection.fixes T).card ≤ b)
    (hm : 385 ≤ (M:ℝ)) (h : Reflection.SidePairs T)
    (hn : 0 < n) (hz : 1 ≤ z) (hc : 0 ≤ C)
    (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (b : L → Bits K),
      grid.value (stack b) ≤ B * (Fintype.card L:ℝ)^2)
    (hw : Stage T x y C H a z m j k n) :
    CarryFamily T x y (rateWith b C a z) ((6*(a:ℝ))*(B*(2*(z:ℝ))^2)) H
      (14*k*a*Module.finrank ℚ K*j) (6113*z) z m j k n := by
  obtain ⟨I,J,fi,fj,r,W,Y,hk,hr,hp,hY,F,ht,ha,hu,hy,he,hap⟩ := hw
  refine W.family hk hr hp hY F hn hz ht ha h hy hb hs hap ?_
  intro ε hε
  refine Eventually.of_forall fun l => ?_
  have hh := W.from_grid hk hr hp (hY l) (F l) hu hm hf
    ht hn ha hc he
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le)
    (by unfold cubic; positivity))

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Change RealLocal
open OAI.NumberTheory.Transcendence.Arith Read366 Profile366 Fontaine93 Weighted93

/-- The endpoint hypotheses already supply all the data for the bound 2592. -/
theorem assemble_2592 {A : ℤ} (hA : A ≤ -(2^60)) (ha : SideAt A) (hg : Geometry A) : CarryAssembly A := by
  obtain ⟨b,hb⟩ := ha
  intro R hR ζ hz hn i
  obtain ⟨C,a,z,hc,ht,hj⟩ := hg R hR ζ hz hn i
  refine ⟨rateWith 2592 C a z,by unfold rateWith Sink.Exterior.charge; positivity,fun j hj' => ?_⟩
  obtain ⟨d,hd⟩ := hj j hj'
  refine ⟨max 385 (max b d),?_⟩
  intro M hm hp F ff nf gf e Z u hf hZ hu
  obtain ⟨hu₀,hm'⟩ := max_le_iff.mp hm
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm'
  obtain ⟨τ,hk⟩ := hd M hm₂ hp F e Z u hf hZ hu
  have side := hb M hm₁ hp F hf τ
  obtain ⟨B,hB,hS⟩ := stack_bound F
  refine ⟨τ,6*(a:ℝ)*(B*(2*(z:ℝ))^2),by positivity,fun k hk' => ?_⟩
  obtain ⟨m,H,hH,n₀,hrow⟩ := hk k hk'
  refine ⟨14*k*a*Module.finrank ℚ F*j,6113*z,z,m,H,hH,n₀,?_⟩
  intro n hn' hp' hev
  have hs := Sink.Exterior.fixes_2592 τ hf hA R hR hz i
  exact stage_family_with hs (by exact_mod_cast hu₀) side hp' ht hc hB hS (hrow n hn' hp' hev)

theorem from_batches_2592 (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → SideAt (-(a:ℤ)))
    (hg : ∀ a : ℕ, 2^60 < a → a < 2^456 → Geometry (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_carries hc (fun a l u => (side_iff _).mp (ha a l u))
    (fun a l u => assemble_2592 (by omega) (ha a l u) (hg a l u)) scan

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms stage_family_with
#print axioms assemble_2592
#print axioms from_batches_2592
