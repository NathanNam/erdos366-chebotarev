import A64Over

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
open OAI.NumberTheory.Beal.Jets NumberField

variable (E : Type) [Field E] [NumberField E]
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

/-- Map the Witt factor and keep the ring of integers fixed. -/
def overMap : Over E A →+* Over E B := Over.lift (Over.l.comp f) Over.r

omit [NumberField E] in
theorem overMap_left (a : A) : overMap E f (Over.l a) = Over.l (f a) :=
  Over.lift_l _ _ _

omit [NumberField E] in
theorem overMap_right (y : 𝓞 E) : overMap E f (Over.r y) = Over.r y :=
  Over.lift_r _ _ _

theorem overMap_proj (t : Over.Ix E) (x : Over E A) :
    Over.proj t (overMap E f x) = f (Over.proj t x) := by
  rw [← Over.sum x]
  simp only [map_sum,map_mul,overMap_left,overMap_right,Over.proj_l_mul,
    Over.proj_r,map_intCast]

end
end Erdos366.Rho
