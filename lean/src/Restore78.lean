import Invert78
namespace Erdos366.CollisionGate
open Matrix NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {E V : Type} [Field E] [NumberField E] [Fintype V] {p b r H : ℕ} [Fact p.Prime]
abbrev Res (E : Type) [Field E] [NumberField E] (H : ℕ) := 𝓞 E ⧸ Ideal.span {(H : 𝓞 E)}

def lowMap (H : ℕ) : 𝓞 E →+* Res E H := Ideal.Quotient.mk _

theorem low_reps (H : ℕ) (hH : 0 < H) :
    ∃ s : (Fin b → Res E H) → Fin b → 𝓞 E,
      (∀ t, lowMap H ∘ s t = t) ∧ (∀ t, box H (s t)) := by
  have pick (t : Res E H) : ∃ y : 𝓞 E, lowMap H y = t ∧
      ∀ σ : E →+* ℂ, ‖σ y‖ ≤ ((H / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨y,hy,hb⟩ := Erdos366.RingGate.centered z H hH
    exact ⟨y,Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy),hb⟩
  choose y hy hb using pick
  exact ⟨fun t => y ∘ t,fun t => funext fun i => hy (t i),fun t i => hb (t i)⟩

def later (hr : r ≤ b) (j : Fin (b-r)) : Fin b := ⟨r+j.val,by omega⟩

def observe (hr : r ≤ b) (H p : ℕ) (x : Fin b → 𝓞 E) :
    (Fin r → Res E (H*p)) × (Fin (b-r) → Res E H) :=
  (fun i => lowMap (H*p) (x (i.castLE hr)),fun i => lowMap H (x (later hr i)))

omit [Fact p.Prime] in
theorem observe_low (hr : r ≤ b) {x y : Fin b → 𝓞 E}
    (eq : observe hr H p x = observe hr H p y) :
    lowMap H ∘ x = lowMap H ∘ y := by
  funext i
  by_cases k : i.val < r
  · have a := congrFun (congrArg Prod.fst eq) (⟨i.val,k⟩ : Fin r)
    have d : ((H*p:ℕ) : 𝓞 E) ∣ x i - y i :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp a)
    rw [Nat.cast_mul] at d
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      (dvd_trans (dvd_mul_right _ _) d))
  · let j : Fin (b-r) := ⟨i.val-r,by omega⟩
    have e : later hr j = i := Fin.ext (Nat.add_sub_of_le (le_of_not_gt k))
    have a := congrFun (congrArg Prod.snd eq) j
    change lowMap H (x (later hr j)) = lowMap H (y (later hr j)) at a
    rw [e] at a
    exact a

omit [Fintype V] in
theorem divided_high (φ : V → 𝓞 E →+* ZMod p) (hr : r ≤ b) (hH : 0 < H)
    (M : Matrix (Fin b) (Fin b) (𝓞 E)) (x y s : Fin b → 𝓞 E)
    (eq : observe hr H p (M *ᵥ ((H : 𝓞 E) • x + s)) =
      observe hr H p (M *ᵥ ((H : 𝓞 E) • y + s))) :
    onLetters φ hr M x = onLetters φ hr M y := by
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul] at eq
  funext v i
  let j := i.castLE hr
  have d : ((H*p:ℕ) : 𝓞 E) ∣
      ((H : 𝓞 E) * (M *ᵥ x) j + (M *ᵥ s) j) - (H * (M *ᵥ y) j + (M *ᵥ s) j) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun (congrArg Prod.fst eq) i))
  rw [Nat.cast_mul,add_sub_add_right_eq_sub,← mul_sub] at d
  obtain ⟨z,hz⟩ := d
  rw [mul_assoc] at hz
  have e := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hH.ne') hz
  have q := congrArg (φ v) e
  rw [map_sub,map_mul,map_natCast,CharP.cast_eq_zero (ZMod p) p,zero_mul,sub_eq_zero] at q
  exact q

theorem low_read (H : ℕ) (M : Matrix (Fin b) (Fin b) (𝓞 E))
    (s : (Fin b → Res E H) → Fin b → 𝓞 E) (rep : ∀ t, lowMap H ∘ s t = t)
    (t : Fin b → Res E H) (x : Fin b → 𝓞 E) :
    lowMap H ∘ (M *ᵥ ((H : 𝓞 E) • x + s t)) = (lowMap H).mapMatrix M *ᵥ t := by
  have z : lowMap (E := E) H H = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have e : lowMap H ∘ ((H : 𝓞 E) • x + s t) = t := by
    funext i
    change lowMap H ((H : 𝓞 E) * x i + s t i) = t i
    rw [map_add,map_mul,z,zero_mul,zero_add]
    exact congrFun (rep t) i
  funext i
  rw [Function.comp_apply,RingHom.map_mulVec,e,RingHom.mapMatrix_apply]

theorem label_card (E : Type) [Field E] [NumberField E]
    (degree : Fintype.card V = Module.finrank ℤ (𝓞 E)) (hr : r ≤ b) (H p : ℕ) [Fact p.Prime] :
    Nat.card ((Fin b → Res E H) × (V → Fin r → ZMod p)) =
      Nat.card ((Fin r → Res E (H*p)) × (Fin (b-r) → Res E H)) := by
  have res (m : ℕ) : Nat.card (Res E m) = m ^ Module.finrank ℤ (𝓞 E) :=
    Ideal.absNorm_span_natCast (S := 𝓞 E) m
  simp only [Nat.card_prod,Nat.card_fun,res,Nat.card_eq_fintype_card (α := V),degree,
    Nat.card_eq_fintype_card (α := ZMod p),ZMod.card,Nat.card_fin]
  rw [mul_pow,mul_pow,mul_right_comm _ ((p^_)^r) _,← pow_add,Nat.add_sub_of_le hr,
    ← pow_mul p,← pow_mul p,mul_comm r]

/-- Norm p ideals furnish the residue maps, without a choice of field coordinates. -/
theorem prime_map (P : Ideal (𝓞 E)) (norm : Ideal.absNorm P = p) :
    ∃ φ : 𝓞 E →+* ZMod p, RingHom.ker φ = P := by
  have card : Nat.card (𝓞 E ⧸ P) = p := norm
  have : Finite (𝓞 E ⧸ P) := Nat.finite_of_card_ne_zero (by
    rw [card]; exact (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite (𝓞 E ⧸ P)
  let e := (ZMod.ringEquivOfPrime (𝓞 E ⧸ P) (Fact.out : p.Prime)
    (Nat.card_eq_fintype_card.symm.trans card)).symm
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk P),?_⟩
  ext x
  rw [RingHom.mem_ker]
  change e (Ideal.Quotient.mk P x) = 0 ↔ _
  rw [← map_zero e,e.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

/-- Exact collision and completion law at the actual distinct primes of norm p. -/
theorem actual_primes {X : Type} [Fintype X] [Nonempty X]
    (P : V → Ideal (𝓞 E)) (distinct : Function.Injective P)
    (norm : ∀ v, Ideal.absNorm (P v) = p)
    (hb : 0 < b) (hr : r ≤ b) (a : X → Fin b → 𝓞 E) (inj : Function.Injective a)
    (R : ℝ) (hR : 0 ≤ R) (inside : ∀ x, energy (a x) ≤ R^2)
    (small : (2*R)^Fintype.card (E →+* ℂ) < p)
    (A : ℕ) (hA : 0 < A) (co : Nat.Coprime A p) :
    ∃ φ : V → 𝓞 E →+* ZMod p, (∀ v, RingHom.ker (φ v) = P v) ∧ Separated φ ∧
      Selected φ a hr A R := by
  choose φ eq using fun v => prime_map (P v) (norm v)
  have sep : Separated φ := by
    unfold Separated
    rw [show (fun v => RingHom.ker (φ v)) = P from funext eq]
    exact distinct
  exact ⟨φ,eq,sep,collision_system φ sep hb hr a inj R hR inside small A hA co⟩

/-- Restore all low residues. The same lifted matrix works at every supported width. -/
theorem restore {φ : V → 𝓞 E →+* ZMod p} (h : Separated φ)
    (degree : Fintype.card V = Module.finrank ℤ (𝓞 E))
    {A : ℕ} {g : V → Seed (ZMod p) b} {M : Matrix (Fin b) (Fin b) (𝓞 E)}
    (lift : Realizes φ A g M) (hr : r ≤ b)
    (u : (V → Fin r → ZMod p) → Fin b → 𝓞 E)
    (right : Function.RightInverse u (onLetters φ hr M))
    (H n : ℕ) (hH : 0 < H) (support : H ∣ (A*p)^n) :
    ∃ s : (Fin b → Res E H) → Fin b → 𝓞 E,
      (∀ t, lowMap H ∘ s t = t) ∧ (∀ t, box H (s t)) ∧
      Function.Bijective (fun z : (Fin b → Res E H) × (V → Fin r → ZMod p) =>
        observe hr H p (M *ᵥ ((H : 𝓞 E) • u z.2 + s z.1))) := by
  obtain ⟨s,rep,size⟩ := low_reps (E := E) (b := b) H hH
  have eq := label_card E degree hr H p
  have : Finite (Res E H) := Nat.finite_of_card_ne_zero (by
    change Ideal.absNorm (Ideal.span {(H : 𝓞 E)}) ≠ 0
    rw [Ideal.absNorm_span_natCast]
    exact (pow_pos hH _).ne')
  have : Finite ((Fin r → Res E (H*p)) × (Fin (b-r) → Res E H)) :=
    Nat.finite_of_card_ne_zero (by rw [← eq];exact Nat.card_pos.ne')
  refine ⟨s,rep,size,(Nat.bijective_iff_injective_and_card _).mpr ⟨?_,eq⟩⟩
  rintro ⟨t,a⟩ ⟨w,c⟩ e
  have low := observe_low hr e
  change lowMap H ∘ (M *ᵥ ((H : 𝓞 E) • u a + s t)) =
    lowMap H ∘ (M *ᵥ ((H : 𝓞 E) • u c + s w)) at low
  rw [low_read H M s rep,low_read H M s rep] at low
  have unit := all_widths h degree lift H n support
  have same : t = w := mulVec_injective_of_isUnit unit low
  subst w
  have high := divided_high φ hr hH M (u a) (u c) (s t) e
  rw [right a,right c] at high
  exact Prod.ext rfl high

#print axioms Res
#print axioms lowMap
#print axioms low_reps
#print axioms later
#print axioms observe
#print axioms observe_low
#print axioms divided_high
#print axioms low_read
#print axioms label_card
#print axioms prime_map
#print axioms actual_primes
#print axioms restore
end
end Erdos366.CollisionGate
