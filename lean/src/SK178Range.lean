import SK178Factor
import SK148Join
import AG21Primes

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- Bound the precision first, then choose the root after the precision.
The cofactor of the original prefix has exactly the required exponent. -/
theorem exactRange178 (hp : p ∈ b.pr) (l k C : ℕ) (R : ℕ → ℕ) :
    ∃ (u : ℕ) (_ : NeZero u) (_ : NeZero (modulus b.pr l * u))
      (_ : modulus b.pr (l+k) ∣ modulus b.pr l * u)
      (F : JetRange (G := G) d p v (modulus b.pr l * u)),
      C ≤ F.prec ∧ R F.prec ≤ F.root ∧
      Erdos366.BlockFlag.exponent v.val.resPrime u = F.prec ∧
      v.val.resPrime.val ^ k ∣ u := by
  let q := v.val.resPrime
  have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  have hlog := Real.log_pos hq
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (d.mesh.z d.mesh.N * jetHeight d G / Real.log q.val))
  have hN₀ : 0 < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN : 0 < (N:ℝ))
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (N:ℝ) hq
  let prec := Fintype.card L + N + C + k
  let root := prec + (e + 1 + R prec)
  have hk : k ≤ prec := by unfold prec; omega
  have hbig : (N:ℝ) ≤ (q.val:ℝ)^(root-prec) :=
    he.le.trans (pow_le_pow_right₀ hq.le (by unfold root; omega))
  have hp' : q ∈ b.pr := (Subtype.ext v.property : q = p).symm ▸ hp
  obtain ⟨u,hu,hd,ho,hpow⟩ := cofactor178 q b.pr hp' k prec hk
  have hw : modulus b.pr (l+k) ∣ modulus b.pr l * u := by
    rw [show modulus b.pr (l+k) = modulus b.pr l * modulus b.pr k by
      simp only [modulus,pow_add]]
    exact mul_dvd_mul_left _ hd
  refine ⟨u,⟨hu.ne'⟩,⟨(mul_pos (modulusPositive _ _) hu).ne'⟩,hw,
    ⟨N,prec,root,hN₀,by unfold prec; omega,by unfold root; omega,?_,
      dvd_mul_of_dvd_right hpow _⟩,?_,?_,ho,(pow_dvd_pow q.val hk).trans hpow⟩
  · change _ ≤ Erdos366.Rho.top q N prec root
    rw [Erdos366.Rho.top,min_eq_left hbig]
    exact (div_le_iff₀ hlog).mp ((le_max_right _ _).trans hN.le)
  · change C ≤ prec
    unfold prec
    omega
  · change R prec ≤ root
    unfold root
    omega

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exactRange178
