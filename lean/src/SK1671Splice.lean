import SK1561End
import SK1653End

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


open IsDedekindDomain Erdos366.BatchGate
omit [IsGalois ℚ E]
set_option maxRecDepth 4600
set_option maxHeartbeats 550000

theorem splice1671 {I J : Type} [Fintype I] [Fintype J]
    (f : I → FinPlace E) (g : J → FinPlace E)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ i k, f i ≠ g k) (j : ℕ) (a : 𝓞 E) (b : ∀ k, rf186 (g k)) :
    ∃ z : 𝓞 E, (∀ i, Ideal.Quotient.mk ((f i).asIdeal ^ j) z =
      Ideal.Quotient.mk ((f i).asIdeal ^ j) a) ∧ ∀ k, residueMap (g k) z = b k := by
  choose u hu using fun k => residue_onto (g k) (b k)
  let w : I ⊕ J → FinPlace E := Sum.elim f g
  have hi : Function.Injective w := by
    rintro (i|k) (i'|k') he
    · exact congrArg Sum.inl (hf he)
    · exact (hd i k' he).elim
    · exact (hd i' k he.symm).elim
    · exact congrArg Sum.inr (hg he)
  let e : I ⊕ J → ℕ := Sum.elim (fun _ => j) (fun _ => 1)
  let W (l : I ⊕ J) := (w l).asIdeal ^ e l
  let c : I ⊕ J → 𝓞 E := Sum.elim (fun _ => a) u
  have hc : Pairwise (fun i k => IsCoprime (W i) (W k)) := by
    intro i k hne
    exact (HeightOneSpectrum.isCoprime_of_ne _ _ (hi.ne hne)).pow
  obtain ⟨z,hz⟩ := Ideal.pi_quotient_surjective (I := W) hc
    (fun l => Ideal.Quotient.mk (W l) (c l))
  refine ⟨z,fun i => hz (.inl i),fun k => ?_⟩
  have he : Ideal.Quotient.mk ((g k).asIdeal ^ 1) z =
      Ideal.Quotient.mk ((g k).asIdeal ^ 1) (u k) := hz (.inr k)
  rw [pow_one] at he
  rw [← hu k,← sub_eq_zero,← map_sub,← RingHom.mem_ker,Erdos366.BatchGate.kernel,
    ← Ideal.Quotient.eq_zero_iff_mem,map_sub,he,sub_self]

omit [NumberField E] in
theorem reduce1671 {m n : ℕ} (hn : n ∣ m) {x y : 𝓞 E}
    (h : modO m x = modO m y) : modO n x = modO n y := by
  rw [← sub_eq_zero,← map_sub,modO_eq_zero] at h ⊢
  obtain ⟨k,rfl⟩ := hn
  rw [Nat.cast_mul] at h
  exact dvd_trans (dvd_mul_right _ _) h

theorem reduceAt1671 (v : FinPlace E) {m : ℕ} (hv : v.resPrime.val ∣ m)
    {x y : 𝓞 E} (h : modO m x = modO m y) : residueMap v x = residueMap v y := by
  rw [← sub_eq_zero,← map_sub,modO_eq_zero] at h
  obtain ⟨z,hz⟩ := h
  rw [← sub_eq_zero,← map_sub,hz,map_mul,map_natCast,(zeroChar186 v m).mpr hv,zero_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.splice1671
#print axioms Erdos366.Skeleton.Neutral.reduce1671
#print axioms Erdos366.Skeleton.Neutral.reduceAt1671
