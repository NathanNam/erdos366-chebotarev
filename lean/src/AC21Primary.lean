import AC21Mod

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets NumberField

variable (E : Type) [Field E]

/-- On a primary quotient, keep the outside factor as a scalar on the smaller input. -/
def primary_embed (P₀ u d : ℕ) : ModO E d →+ ModO E (P₀*d) :=
  (embed E P₀ d).comp (u • AddMonoidHom.id (ModO E d))

theorem primary_apply (P₀ u d : ℕ) (x : ModO E d) :
    primary_embed E P₀ u d x = embed E P₀ d (u • x) := rfl

theorem primary_inj [NumberField E] (P₀ u d : ℕ) [NeZero P₀] (hu : Nat.Coprime u d) :
    Function.Injective (primary_embed E P₀ u d) := by
  have hc : IsCoprime (u:ModO E d) (d:ModO E d) := hu.cast
  rw [ModO.cast_self,isCoprime_zero_right] at hc
  intro x y hxy
  rw [primary_apply,primary_apply] at hxy
  have he := embed_injective E P₀ d hxy
  rw [nsmul_eq_mul,nsmul_eq_mul] at he
  exact hc.mul_left_cancel he

theorem red_primary (P P₀ u : ℕ) (hp : P=P₀*u) {d n : ℕ}
    (hn : d ∣ n) (h : P₀*d ∣ P*n) (x : ModO E n) :
    red E h (embed E P n x) = primary_embed E P₀ u d (red E hn x) := by
  obtain ⟨a,rfl⟩ := modO_surjective x
  rw [embed_modO,red_modO,red_modO,primary_apply,← map_nsmul,embed_modO]
  rw [hp,Nat.cast_mul,mul_assoc,nsmul_eq_mul]

theorem primary_mul (P₀ u d : ℕ) (a : 𝓞 E) (x : ModO E d) :
    primary_embed E P₀ u d (modO d a * x) =
      modO (P₀*d) a * primary_embed E P₀ u d x := by
  rw [primary_apply,primary_apply,← embed_mul, mul_smul_comm]

end
end Erdos366.Prefix
