import AbelPackets
import LevelPermStage

/-! Selection of a single extension and a single even degree for
the four simultaneous errors in Section 9. -/
namespace Global366.SlotEnergy.Component
open Splice.Cross.Tail Splice.Cross.Tail.Sink
open Splice.Cross.Tail.Reflection.Progression
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

/-- Once the three outer scales have been fixed, one positive even
degree suffices for the growth threshold and the remaining error. -/
theorem packet_of_carries {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {M j k p q z m : ℕ} {T : Slots K M} {x y : K} {C B H : ℝ}
    (hT : NullPairs T) (hc : 0 ≤ C) (hb : 0 ≤ B) (hh : 1 ≤ H)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hm : 0 < M)
    (hround : 4*C/j ≤ 1/2000)
    (hprime : 2*C*j/M ≤ 1/2000)
    (hstep : 8*B*j/k ≤ 1/2000)
    (hf : ∀ n : ℕ, Even n → 0 < n → CarryFamily T x y C B H p q z m j k n) :
    HasPacket x y := by
  obtain ⟨W,hW,hw⟩ := bounded_bits K
  let U := Splice.Cross.Tail.curve p z W
  obtain ⟨n₀,_,hdeg⟩ := cutoff U
  obtain ⟨n₁,hgrowth⟩ := growth_threshold ((p:ℝ)*q) H m ((1/2000)/2)
  let n := 2*(n₀+n₁+j+k)
  have hn : 0 < n := by unfold n; omega
  have he : Even n := even_two_mul _
  obtain ⟨h1,h2⟩ := hgrowth n (by unfold n; omega)
  have hη : (0:ℝ) < 1/2000 := by norm_num
  have hi := family_inputs hn he hW (family_of_carries hT hw (hf n he hn)) hη
  have hr := input_rows (by positivity) hh hη h1 h2 hi
  refine ⟨n,hn,he,?_⟩
  change AtCost x y n 0.027165
  apply cost_of_rows hr (by norm_num)
  have hJ : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hK : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hM : (0:ℝ) < (M:ℝ) := by exact_mod_cast hm
  have hnj : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by unfold n; omega)
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
  refine (shrink C B U j M k n (1/2000) hc hb hJ hK hM hnj hnk).trans ?_
  linarith only [hround,hprime,hstep,hdeg n (by unfold n; omega)]

/-- The archimedean coefficient is fixed before j and the prime M.
Only the residue coefficient and later constants may depend on the
extension chosen at M. -/
theorem packet_budget (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (x y : F) (hy : y ≠ 0)
    (hf : ∀ (M : ℕ), M.Prime → 385 ≤ M →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
        (_ : Algebra F K) (_ : IsScalarTower ℚ F K),
        Imaginary K ∧ ∃ T : Slots K M, (Reflection.fixes T).card ≤ Module.finrank ℚ F)
    (hs : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}
      (T : Slots K M) (x y : K), y ≠ 0 → ∀ j k : ℕ, 0 < j → 0 < k →
      ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, Even n → 0 < n →
        Stage T x y (Dsource/6) H 5 4 1 j k n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : Algebra F K) (_ : IsScalarTower ℚ F K),
      Imaginary K ∧ HasPacket (incl F K x) (incl F K y) := by
  have hd : 0 ≤ Dsource := Dsource_eq.symm ▸ Spectral93.dplus_nonneg
  let C := rateWith (Module.finrank ℚ F) (Dsource/6) 5 4
  have hc : 0 ≤ C := by unfold C rateWith Sink.Exterior.charge; positivity
  obtain ⟨j,hj,hround⟩ := cutoff (4*C)
  obtain ⟨m₀,_,hprime⟩ := cutoff (2*C*j)
  obtain ⟨M,hM,hp⟩ := Nat.exists_infinite_primes (max 385 m₀)
  obtain ⟨hm,hM'⟩ := max_le_iff.mp hM
  obtain ⟨K,fK,nK,gK,aK,iK,hi,T,hT⟩ := hf M hp hm
  refine ⟨K,fK,nK,gK,aK,iK,hi,?_⟩
  let : NeZero M := ⟨hp.ne_zero⟩
  have side := Reflection.from_table T (table_pairs hp (by omega))
  have hnull := (Reflection.null_iff_side T).mpr side
  obtain ⟨b,hb,hstack⟩ := stack_bound K
  let B : ℝ := (6*((5:ℕ):ℝ))*(b*(2*((4:ℕ):ℝ))^2)
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨k,hk,hstep⟩ := cutoff (8*B*j)
  obtain ⟨H,hH,hrow⟩ := hs K T (incl F K x) (incl F K y)
    ((map_ne_zero _).mpr hy) j k hj hk
  refine packet_of_carries (p := 14*k*5*Module.finrank ℚ K*j) (q := 6113*4)
    (z := 4) (m := 1) hnull hc hB hH hj hk hp.pos
    (hround j le_rfl) (hprime M hM') (hstep k le_rfl) ?_
  intro n he hn
  exact stage_family_with hT (by exact_mod_cast hm) side hn (by decide)
    (by positivity) hb hstack (hrow n he hn)

end
end Global366.SlotEnergy.Component

open Global366.SlotEnergy.Component
#print axioms packet_of_carries
#print axioms packet_budget
