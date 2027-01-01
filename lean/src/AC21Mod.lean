import AC21Length
import AB20Meet

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets NumberField

variable (E : Type) [Field E] (P n : ℕ)

/-- Multiplication by P from modulus n into modulus Pn. -/
def embed : ModO E n →+ ModO E (P*n) :=
  (modO n).toAddMonoidHom.liftOfSurjective modO_surjective
    ⟨P • (modO (P*n)).toAddMonoidHom, by
      intro x hx
      obtain ⟨y,rfl⟩ := modO_eq_zero.mp hx
      change P • modO (P*n) ((n : 𝓞 E)*y) = 0
      rw [nsmul_eq_mul,← map_natCast (modO (K:=E) (P*n)),← map_mul,modO_eq_zero,Nat.cast_mul,← mul_assoc]
      exact dvd_mul_right _ _⟩

@[simp]
theorem embed_modO (x : 𝓞 E) :
    embed E P n (modO n x) = modO (P*n) ((P:𝓞 E)*x) := by
  rw [map_mul,map_natCast,← nsmul_eq_mul]
  exact AddMonoidHom.liftOfRightInverse_comp_apply ..

def red {d n : ℕ} (h : d ∣ n) : ModO E n →+ ModO E d :=
  (OAI.NumberTheory.Beal.Jets.reduce h).toAddMonoidHom

@[simp]
theorem red_modO {d n : ℕ} (h : d ∣ n) (x : 𝓞 E) :
    red E h (modO n x) = modO d x := reduce_modO h x

theorem red_embed {d n : ℕ} (h : d ∣ n) (x : ModO E n) :
    red E (mul_dvd_mul_left P h) (embed E P n x) = embed E P d (red E h x) := by
  obtain ⟨a,rfl⟩ := modO_surjective x
  rw [embed_modO,red_modO,red_modO,embed_modO]

theorem red_smul {d n : ℕ} (h : d ∣ n) (x : ModO E n) :
    red E (dvd_mul_of_dvd_right h P) (embed E P n x) = P • red E h x := by
  obtain ⟨a,rfl⟩ := modO_surjective x
  rw [embed_modO,red_modO,red_modO,map_mul,map_natCast,nsmul_eq_mul]

theorem embed_mul (a : 𝓞 E) (x : ModO E n) :
    embed E P n (modO n a * x) = modO (P*n) a * embed E P n x := by
  obtain ⟨b,rfl⟩ := modO_surjective x
  rw [← map_mul,embed_modO,embed_modO,← map_mul,mul_left_comm]

theorem embed_injective [NumberField E] [NeZero P] : Function.Injective (embed E P n) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x
  obtain ⟨a,rfl⟩ := modO_surjective x
  rw [embed_modO,modO_eq_zero,modO_eq_zero,Nat.cast_mul]
  exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (NeZero.ne P) : (P:𝓞 E)≠0)).mp

theorem mod_sequence [NumberField E] [NeZero P] [NeZero n] :
    Sequence (embed E P n) (red E (dvd_mul_right P n)) := by
  refine ⟨embed_injective E P n,surj_reduce (dvd_mul_right P n),?_,?_⟩
  · intro y
    obtain ⟨a,rfl⟩ := modO_surjective y
    rw [red_modO,modO_eq_zero]
    rintro ⟨b,rfl⟩
    exact ⟨modO n b,embed_modO E P n b⟩
  · intro x
    obtain ⟨a,rfl⟩ := modO_surjective x
    rw [embed_modO,red_modO,modO_eq_zero]
    exact dvd_mul_right _ _

end
end Erdos366.Prefix
