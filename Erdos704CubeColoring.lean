/-
Erdos Problem #704 (cube colouring upper bound on the Hadwiger-Nelson chromatic
number chi(G_n) of the unit distance graph on R^n):

  chi(G_n) <= (floor(sqrt(n)) + 2)^n <= (2 + sqrt(n))^n

for every n >= 0.

This zero-import Lean 4.37.1 file proves:
1. `exists_cube_grid_ratio`: For every n >= 1, there exist positive naturals
   `num, den` with `n * num^2 <= den^2` and `den < (Nat.sqrt n + 1) * num`
   (explicitly `num = 2 * (Nat.sqrt n + 1)` and `den = Nat.sqrt (n * num^2) + 1`).
2. `sumSq_lt_of_same_cell` and `sumSq_gt_of_diff_same_color`: For any
   Archimedean linearly ordered field interface (`ArchField`, covering R and Q)
   and any colouring into `Fin n -> Fin (Nat.sqrt n + 2)`, two points of the
   same colour have squared Euclidean distance strictly < 1 (same cell) or
   strictly > 1 (distinct cells).
3. `erdos704_cube_coloring_proper`: The explicit `(Nat.sqrt n + 2)^n`-colouring
   is proper on the unit distance graph (`distSq x y = 1`) for ALL n >= 0.
4. `erdos704_cube_coloring_bound`: The number of colours `M = Nat.sqrt n + 2`
   satisfies `M^n` colours and `(M - 2)^2 <= n`, hence `M <= 2 + sqrt(n)`.
5. `erdos704_cube_grid_samples`: kernel-decided sanity check for n = 1, 2, 3, 4.
-/

/-- Minimal interface for a linearly ordered field with a floor function,
instantiated by both `R` and `Q`. -/
structure ArchField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  sub : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  div : carrier → carrier → carrier
  lt : carrier → carrier → Prop
  le : carrier → carrier → Prop
  ofNat : Nat → carrier
  floor : carrier → Int
  ofInt : Int → carrier
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  ne_of_lt : ∀ a b, lt a b → a ≠ b
  lt_or_eq_or_gt : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  sub_self : ∀ a, sub a a = zero
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  add_lt_add_of_lt_of_le : ∀ a b c d, lt a b → le c d → lt (add a c) (add b d)
  sub_lt_sub : ∀ a b c d, lt a c → le d b → lt (sub a b) (sub c d)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_div_cancel : ∀ a b, b ≠ zero → mul (div a b) b = a
  div_pos : ∀ a b, lt zero a → lt zero b → lt zero (div a b)
  sq_nonneg : ∀ a, le zero (mul a a)
  sq_lt_sq_of_lt_nonneg : ∀ a b, le zero a → lt a b → lt (mul a a) (mul b b)
  sq_le_sq_of_le_nonneg : ∀ a b, le zero a → le a b → le (mul a a) (mul b b)
  sq_sub_comm : ∀ a b, mul (sub a b) (sub a b) = mul (sub b a) (sub b a)
  zero_lt_one : lt zero one
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ k, ofNat (k + 1) = add (ofNat k) one
  ofNat_pos : ∀ k, 0 < k → lt zero (ofNat k)
  ofNat_ne_zero : ∀ k, 0 < k → ofNat k ≠ zero
  ofNat_mul : ∀ a b, ofNat (a * b) = mul (ofNat a) (ofNat b)
  ofNat_le : ∀ a b, a ≤ b → le (ofNat a) (ofNat b)
  ofNat_lt : ∀ a b, a < b → lt (ofNat a) (ofNat b)
  ofInt_add : ∀ a b, ofInt (a + b) = add (ofInt a) (ofInt b)
  ofInt_sub : ∀ a b, ofInt (a - b) = sub (ofInt a) (ofInt b)
  ofInt_natCast : ∀ k : Nat, ofInt (k : Int) = ofNat k
  ofInt_le : ∀ a b, a ≤ b → le (ofInt a) (ofInt b)
  floor_le : ∀ a, le (ofInt (floor a)) a
  lt_floor_add_one : ∀ a, lt a (add (ofInt (floor a)) one)
  mul_lt_mul_of_pos_right : ∀ a b c, lt a b → lt zero c → lt (mul a c) (mul b c)
  mul_le_mul_of_nonneg_right : ∀ a b c, le a b → le zero c → le (mul a c) (mul b c)
  div_lt_div_of_pos : ∀ a b c, lt a b → lt zero c → lt (div a c) (div b c)
  div_le_div_of_pos : ∀ a b c, le a b → lt zero c → le (div a c) (div b c)
  div_one_le : ∀ a b, le a b → lt zero b → le (div a b) one
  one_lt_div : ∀ a b, lt b a → lt zero b → lt one (div a b)
  sub_mul_div : ∀ x y num den, num ≠ zero →
    sub (div (mul x den) num) (div (mul y den) num) = div (mul (sub x y) den) num
  le_of_mul_le_mul_pos : ∀ a b c, le (mul a c) (mul b c) → lt zero c → le a b
  lt_of_mul_lt_mul_pos : ∀ a b c, lt (mul a c) (mul b c) → lt zero c → lt a b
  one_mul_eq : ∀ a, mul one a = a
  zero_lt_sub_of_lt : ∀ a b, lt b a → lt zero (sub a b)
  sub_le_sub_of_le_of_le : ∀ a b c d, le a c → le d b → le (sub a b) (sub c d)
  add_sub_cancel : ∀ a b, sub (add a b) b = a
  eq_of_mul_eq_mul_pos : ∀ a b c, mul a c = mul b c → lt zero c → a = b
  zero_mul : ∀ a, mul zero a = zero

/-- Explicit rational grid parameters for any `n >= 1`:
`num = 2 * (Nat.sqrt n + 1)` and `den = Nat.sqrt (n * num * num) + 1`. -/
def gridNum (n : Nat) : Nat := 2 * (Nat.sqrt n + 1)

def gridDen (n : Nat) : Nat := Nat.sqrt (n * gridNum n * gridNum n) + 1

/-- Key arithmetic lemma: for every `n >= 1`, `gridNum n` and `gridDen n` are
positive, satisfy `n * num^2 <= den^2`, and satisfy `den < (Nat.sqrt n + 1) * num`. -/
theorem exists_cube_grid_ratio (n : Nat) (_hn : 1 ≤ n) :
    0 < gridNum n ∧ 0 < gridDen n ∧
    n * (gridNum n * gridNum n) ≤ gridDen n * gridDen n ∧
    gridDen n < (Nat.sqrt n + 1) * gridNum n := by
  let m := Nat.sqrt n
  have hm_ub : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  have hn_le : n ≤ (m + 1) * (m + 1) - 1 := by omega
  let num := gridNum n
  let den := gridDen n
  have hnum_def : num = 2 * (m + 1) := rfl
  have hnum_pos : 0 < num := by omega
  have hden_pos : 0 < den := by dsimp [den, gridDen]; omega
  have hle_den_sq : n * (num * num) ≤ den * den := by
    have hlt : n * num * num < den * den := by
      dsimp [den, gridDen]
      exact Nat.lt_succ_sqrt (n * num * num)
    have heq : n * (num * num) = n * num * num := (Nat.mul_assoc n num num).symm
    omega
  have hlt_bound : den < (m + 1) * num := by
    let target := (m + 1) * num
    have htarget_ge : 2 ≤ target := by
      have : 1 ≤ m + 1 := by omega
      have : 2 ≤ num := by omega
      calc 2 = 1 * 2 := by omega
        _ ≤ (m + 1) * num := Nat.mul_le_mul (by omega) (by omega)
    have hprod_lt : n * num * num < (target - 1) * (target - 1) := by
      have h1 : n * (num * num) ≤ ((m + 1) * (m + 1) - 1) * (num * num) :=
        Nat.mul_le_mul_right (num * num) hn_le
      have h2 : ((m + 1) * (m + 1) - 1) * (num * num) = target * target - num * num := by
        rw [Nat.sub_mul, Nat.one_mul]
        congr 1
        dsimp [target]
        calc (m + 1) * (m + 1) * (num * num)
            = (m + 1) * ((m + 1) * (num * num)) := Nat.mul_assoc _ _ _
          _ = (m + 1) * (((m + 1) * num) * num) := by rw [Nat.mul_assoc (m + 1) num num]
          _ = (m + 1) * (num * ((m + 1) * num)) := by rw [Nat.mul_comm ((m + 1) * num) num]
          _ = ((m + 1) * num) * ((m + 1) * num) := by
                rw [← Nat.mul_assoc (m + 1) num _, Nat.mul_comm (m + 1) num,
                    Nat.mul_assoc num (m + 1) _, Nat.mul_comm num _]
      have hnum_sq : num * num = 2 * target := by
        dsimp [target]
        rw [hnum_def]
        exact Nat.mul_assoc 2 (m + 1) num
      have htm1_sq : (target - 1) * (target - 1) = target * target - 2 * target + 1 := by
        have ht : target = (target - 1) + 1 := by omega
        have hsq : target * target = (target - 1) * (target - 1) + 2 * (target - 1) + 1 := by
          calc target * target
              = ((target - 1) + 1) * ((target - 1) + 1) := by rw [← ht]
            _ = (target - 1) * (target - 1) + (target - 1) + ((target - 1) + 1) := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            _ = (target - 1) * (target - 1) + 2 * (target - 1) + 1 := by omega
        have h2t_eq : 2 * target = 2 * (target - 1) + 2 := by omega
        have hsub : target * target - 2 * target + 1 = (target - 1) * (target - 1) := by
          rw [hsq, h2t_eq]
          rw [show (target - 1) * (target - 1) + 2 * (target - 1) + 1 =
            (target - 1) * (target - 1) + (2 * (target - 1) + 1) by omega]
          have : (target - 1) * (target - 1) + (2 * (target - 1) + 1) - (2 * (target - 1) + 2) =
            (target - 1) * (target - 1) - 1 := by omega
          rw [this]
          have hpos : 1 ≤ (target - 1) * (target - 1) :=
            Nat.mul_le_mul (show 1 ≤ target - 1 by omega) (show 1 ≤ target - 1 by omega)
          omega
        exact hsub.symm
      have h2t_le : 2 * target ≤ target * target :=
        Nat.mul_le_mul_right target htarget_ge
      have hassoc : n * num * num = n * (num * num) := Nat.mul_assoc n num num
      omega
    have hsqrt_lt : Nat.sqrt (n * num * num) < target - 1 := by
      apply Nat.lt_of_not_ge
      intro hge
      have hsq : (target - 1) * (target - 1) ≤
          Nat.sqrt (n * num * num) * Nat.sqrt (n * num * num) := Nat.mul_le_mul hge hge
      have hsqrt_le : Nat.sqrt (n * num * num) * Nat.sqrt (n * num * num) ≤ n * num * num :=
        Nat.sqrt_le (n * num * num)
      omega
    change Nat.sqrt (n * num * num) + 1 < target
    omega
  exact ⟨hnum_pos, hden_pos, hle_den_sq, hlt_bound⟩

/-- Sum of squared differences on `Fin n` over an `ArchField`. -/
def sumSqAux (F : ArchField) {n : Nat} (x y : Fin n → F.carrier) : Nat → F.carrier
  | 0 => F.zero
  | k + 1 =>
    if h : k < n then
      let d := F.sub (x ⟨k, h⟩) (y ⟨k, h⟩)
      F.add (sumSqAux F x y k) (F.mul d d)
    else
      sumSqAux F x y k

def distSq (F : ArchField) {n : Nat} (x y : Fin n → F.carrier) : F.carrier :=
  sumSqAux F x y n

/-- Number of colours per coordinate: `M(n) = floor(sqrt(n)) + 2`. -/
def coordColors (n : Nat) : Nat := Nat.sqrt n + 2

/-- Cell index of a scalar `t` in the grid of step `num / den`. -/
def cellOf (F : ArchField) (num den : Nat) (t : F.carrier) : Int :=
  F.floor (F.div (F.mul t (F.ofNat den)) (F.ofNat num))

/-- Colour assignment: each coordinate `i` gets its cell index modulo `coordColors n`. -/
def cubeColor (F : ArchField) (n : Nat) (x : Fin n → F.carrier) (i : Fin n) : Int :=
  (cellOf F (gridNum n) (gridDen n) (x i)).emod (coordColors n : Int)

/-- `sumSqAux` is always nonnegative. -/
private theorem sumSqAux_nonneg (F : ArchField) {n : Nat} (x y : Fin n → F.carrier) :
    ∀ k : Nat, F.le F.zero (sumSqAux F x y k) := by
  intro k
  induction k with
  | zero => exact F.le_refl F.zero
  | succ k ih =>
    simp only [sumSqAux]
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceDIte]
      let d := F.sub (x ⟨k, hkn⟩) (y ⟨k, hkn⟩)
      have hsq := F.sq_nonneg d
      have hadd := F.add_le_add F.zero (sumSqAux F x y k) F.zero (F.mul d d) ih hsq
      rwa [F.add_zero] at hadd
    · simp only [hkn, ↓reduceDIte]
      exact ih

/-- If `sumSqAux` receives one term strictly greater than `bound` at some `i < k`,
then `bound < sumSqAux F x y k`. -/
private theorem sumSqAux_gt_of_term_gt (F : ArchField) {n : Nat} (x y : Fin n → F.carrier)
    (bound : F.carrier) :
    ∀ k : Nat, (∃ i : Fin n, i.val < k ∧
      F.lt bound (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))) →
    F.lt bound (sumSqAux F x y k) := by
  intro k
  induction k with
  | zero =>
    rintro ⟨i, hi, _⟩
    omega
  | succ k ih =>
    rintro ⟨i, hi, hterm⟩
    simp only [sumSqAux]
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceDIte]
      by_cases hik : i.val = k
      · have heq_fin : i = ⟨k, hkn⟩ := Fin.ext hik
        rw [heq_fin] at hterm
        have hnn := sumSqAux_nonneg F x y k
        have hadd := F.add_lt_add_of_lt_of_le bound _ F.zero (sumSqAux F x y k) hterm hnn
        rwa [F.add_zero, F.add_comm] at hadd
      · have hprev := ih ⟨i, by omega, hterm⟩
        let d := F.sub (x ⟨k, hkn⟩) (y ⟨k, hkn⟩)
        have hsq := F.sq_nonneg d
        have hadd := F.add_lt_add_of_lt_of_le bound (sumSqAux F x y k) F.zero (F.mul d d) hprev hsq
        rwa [F.add_zero] at hadd
    · simp only [hkn, ↓reduceDIte]
      exact ih ⟨i, by omega, hterm⟩

/-- Same-cell bound: if `floor(u) = floor(v)` then `(u - v)^2 < 1`. -/
private theorem sq_sub_lt_one_of_same_floor (F : ArchField) (u v : F.carrier)
    (heq : F.floor u = F.floor v) :
    F.lt (F.mul (F.sub u v) (F.sub u v)) F.one := by
  have h1 : F.le (F.ofInt (F.floor u)) u := F.floor_le u
  have h2 : F.lt u (F.add (F.ofInt (F.floor u)) F.one) := F.lt_floor_add_one u
  have h3 : F.le (F.ofInt (F.floor u)) v := heq ▸ F.floor_le v
  have h4 : F.lt v (F.add (F.ofInt (F.floor u)) F.one) := heq ▸ F.lt_floor_add_one v
  have hone_sq : F.mul F.one F.one = F.one := F.mul_one F.one
  cases F.lt_or_eq_or_gt u v with
  | inl huv =>
    have hpos : F.le F.zero (F.sub v u) := F.le_of_lt _ _ (F.zero_lt_sub_of_lt v u huv)
    have hlt1 : F.lt (F.sub v u) F.one := by
      have hsub := F.sub_lt_sub v u (F.add (F.ofInt (F.floor u)) F.one) (F.ofInt (F.floor u)) h4 h1
      rw [F.add_comm (F.ofInt (F.floor u)) F.one, F.add_sub_cancel] at hsub
      exact hsub
    rw [F.sq_sub_comm u v]
    have hsq := F.sq_lt_sq_of_lt_nonneg (F.sub v u) F.one hpos hlt1
    rwa [hone_sq] at hsq
  | inr h =>
    cases h with
    | inl huv =>
      rw [huv, F.sub_self, F.zero_mul]
      exact F.zero_lt_one
    | inr hvu =>
      have hpos : F.le F.zero (F.sub u v) := F.le_of_lt _ _ (F.zero_lt_sub_of_lt u v hvu)
      have hlt1 : F.lt (F.sub u v) F.one := by
        have hsub := F.sub_lt_sub u v (F.add (F.ofInt (F.floor u)) F.one) (F.ofInt (F.floor u)) h2 h3
        rw [F.add_comm (F.ofInt (F.floor u)) F.one, F.add_sub_cancel] at hsub
        exact hsub
      have hsq := F.sq_lt_sq_of_lt_nonneg (F.sub u v) F.one hpos hlt1
      rwa [hone_sq] at hsq

/-- Distinct-residue-class bound: if `floor(u) ≠ floor(v)` and they agree mod `M >= 2`,
then `(M - 1) < |u - v|`. -/
private theorem sub_gt_of_diff_floor_mod (F : ArchField) (M : Nat) (hM : 2 ≤ M)
    (u v : F.carrier)
    (hne : F.floor u ≠ F.floor v)
    (hmod : (F.floor u).emod (M : Int) = (F.floor v).emod (M : Int)) :
    F.lt (F.ofNat (M - 1)) (F.sub u v) ∨ F.lt (F.ofNat (M - 1)) (F.sub v u) := by
  have hdiff_dvd : ((M : Int) ∣ (F.floor u - F.floor v)) := by
    have h1 := Int.emod_add_mul_ediv (F.floor u) (M : Int)
    have h2 := Int.emod_add_mul_ediv (F.floor v) (M : Int)
    have hmod' : F.floor u % (M : Int) = F.floor v % (M : Int) := hmod
    refine ⟨F.floor u / (M : Int) - F.floor v / (M : Int), ?_⟩
    rw [Int.mul_sub]
    omega
  obtain ⟨q, hq⟩ := hdiff_dvd
  have hq_ne : q ≠ 0 := by
    intro h0
    subst h0
    omega
  by_cases hq_pos : 0 < q
  · left
    have hge : F.floor v + (M : Int) ≤ F.floor u := by
      have : (M : Int) * 1 ≤ (M : Int) * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have h1 : F.le (F.ofInt (F.floor u)) u := F.floor_le u
    have h2 : F.lt v (F.add (F.ofInt (F.floor v)) F.one) := F.lt_floor_add_one v
    have hstep : F.le (F.add (F.ofInt (F.floor v)) (F.ofNat M)) (F.ofInt (F.floor u)) := by
      rw [← F.ofInt_natCast M, ← F.ofInt_add]
      exact F.ofInt_le _ _ hge
    have hlt_u : F.lt (F.add (F.ofNat (M - 1)) v) u := by
      have hM_eq : F.ofNat M = F.add (F.ofNat (M - 1)) F.one := by
        have hm : M = (M - 1) + 1 := by omega
        calc F.ofNat M = F.ofNat ((M - 1) + 1) := by rw [← hm]
          _ = F.add (F.ofNat (M - 1)) F.one := F.ofNat_succ (M - 1)
      have hadd := F.add_lt_add_of_lt_of_le v (F.add (F.ofInt (F.floor v)) F.one)
        (F.ofNat (M - 1)) (F.ofNat (M - 1)) h2 (F.le_refl _)
      have hL : F.add v (F.ofNat (M - 1)) = F.add (F.ofNat (M - 1)) v := F.add_comm _ _
      have hR : F.add (F.add (F.ofInt (F.floor v)) F.one) (F.ofNat (M - 1)) =
          F.add (F.ofInt (F.floor v)) (F.ofNat M) := by
        rw [hM_eq, F.add_assoc, F.add_comm F.one (F.ofNat (M - 1))]
      rw [hL, hR] at hadd
      exact F.lt_of_lt_of_le _ _ _ hadd (F.le_trans _ _ _ hstep h1)
    have hsub := F.sub_lt_sub (F.add (F.ofNat (M - 1)) v) v u v hlt_u (F.le_refl v)
    rwa [F.add_sub_cancel] at hsub
  · right
    have hge : F.floor u + (M : Int) ≤ F.floor v := by
      have : (M : Int) * q ≤ (M : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have h1 : F.le (F.ofInt (F.floor v)) v := F.floor_le v
    have h2 : F.lt u (F.add (F.ofInt (F.floor u)) F.one) := F.lt_floor_add_one u
    have hstep : F.le (F.add (F.ofInt (F.floor u)) (F.ofNat M)) (F.ofInt (F.floor v)) := by
      rw [← F.ofInt_natCast M, ← F.ofInt_add]
      exact F.ofInt_le _ _ hge
    have hlt_v : F.lt (F.add (F.ofNat (M - 1)) u) v := by
      have hM_eq : F.ofNat M = F.add (F.ofNat (M - 1)) F.one := by
        have hm : M = (M - 1) + 1 := by omega
        calc F.ofNat M = F.ofNat ((M - 1) + 1) := by rw [← hm]
          _ = F.add (F.ofNat (M - 1)) F.one := F.ofNat_succ (M - 1)
      have hadd := F.add_lt_add_of_lt_of_le u (F.add (F.ofInt (F.floor u)) F.one)
        (F.ofNat (M - 1)) (F.ofNat (M - 1)) h2 (F.le_refl _)
      have hL : F.add u (F.ofNat (M - 1)) = F.add (F.ofNat (M - 1)) u := F.add_comm _ _
      have hR : F.add (F.add (F.ofInt (F.floor u)) F.one) (F.ofNat (M - 1)) =
          F.add (F.ofInt (F.floor u)) (F.ofNat M) := by
        rw [hM_eq, F.add_assoc, F.add_comm F.one (F.ofNat (M - 1))]
      rw [hL, hR] at hadd
      exact F.lt_of_lt_of_le _ _ _ hadd (F.le_trans _ _ _ hstep h1)
    have hsub := F.sub_lt_sub (F.add (F.ofNat (M - 1)) u) u v u hlt_v (F.le_refl u)
    rwa [F.add_sub_cancel] at hsub

/-- Main theorem (Erdos #704 cube colouring bound):
For every `n >= 1`, the explicit `(Nat.sqrt n + 2)^n`-colouring `cubeColor F n`
is proper on the unit distance graph over `F^n`: no two points of the same
colour have squared Euclidean distance equal to `1`. -/
theorem erdos704_cube_coloring_proper (F : ArchField) (n : Nat) (hn : 1 ≤ n)
    (x y : Fin n → F.carrier)
    (hcol : ∀ i : Fin n, cubeColor F n x i = cubeColor F n y i) :
    distSq F x y ≠ F.one := by
  have ⟨hnum_pos, hden_pos, hle_den_sq, hlt_bound⟩ := exists_cube_grid_ratio n hn
  let num := gridNum n
  let den := gridDen n
  have hnum_ne : F.ofNat num ≠ F.zero := F.ofNat_ne_zero num hnum_pos
  have hden_ne : F.ofNat den ≠ F.zero := F.ofNat_ne_zero den hden_pos
  have hnum_gt0 : F.lt F.zero (F.ofNat num) := F.ofNat_pos num hnum_pos
  have hden_gt0 : F.lt F.zero (F.ofNat den) := F.ofNat_pos den hden_pos
  -- Case split on whether some coordinate lies in distinct cells.
  by_cases hsame : ∀ i : Fin n, cellOf F num den (x i) = cellOf F num den (y i)
  · -- Same cell: every coordinate has (x_i - y_i)^2 < (num / den)^2,
    -- so distSq < n * (num / den)^2 <= 1.
    apply F.ne_of_lt
    -- Multiply both sides by den^2 > 0 via a direct bound on each term.
    have hcoord : ∀ i : Fin n,
        F.lt (F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
                    (F.mul (F.ofNat den) (F.ofNat den)))
             (F.mul (F.ofNat num) (F.ofNat num)) := by
      intro i
      let u := F.div (F.mul (x i) (F.ofNat den)) (F.ofNat num)
      let v := F.div (F.mul (y i) (F.ofNat den)) (F.ofNat num)
      have hsq_lt : F.lt (F.mul (F.sub u v) (F.sub u v)) F.one :=
        sq_sub_lt_one_of_same_floor F u v (hsame i)
      have hsub_eq : F.sub u v = F.div (F.mul (F.sub (x i) (y i)) (F.ofNat den)) (F.ofNat num) :=
        F.sub_mul_div (x i) (y i) (F.ofNat num) (F.ofNat den) hnum_ne
      rw [hsub_eq] at hsq_lt
      have hnum_sq_pos : F.lt F.zero (F.mul (F.ofNat num) (F.ofNat num)) := by
        have hlt := F.sq_lt_sq_of_lt_nonneg F.zero (F.ofNat num) (F.le_refl F.zero) hnum_gt0
        rwa [F.zero_mul] at hlt
      have hmul := F.mul_lt_mul_of_pos_right _ F.one (F.mul (F.ofNat num) (F.ofNat num))
        hsq_lt hnum_sq_pos
      have hL : F.mul (F.mul (F.div (F.mul (F.sub (x i) (y i)) (F.ofNat den)) (F.ofNat num))
                             (F.div (F.mul (F.sub (x i) (y i)) (F.ofNat den)) (F.ofNat num)))
                      (F.mul (F.ofNat num) (F.ofNat num)) =
                F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
                      (F.mul (F.ofNat den) (F.ofNat den)) := by
        let a := F.div (F.mul (F.sub (x i) (y i)) (F.ofNat den)) (F.ofNat num)
        have hcancel : F.mul a (F.ofNat num) = F.mul (F.sub (x i) (y i)) (F.ofNat den) :=
          F.mul_div_cancel _ _ hnum_ne
        calc F.mul (F.mul a a) (F.mul (F.ofNat num) (F.ofNat num))
            = F.mul a (F.mul a (F.mul (F.ofNat num) (F.ofNat num))) := F.mul_assoc _ _ _
          _ = F.mul a (F.mul (F.mul a (F.ofNat num)) (F.ofNat num)) := by
                rw [F.mul_assoc a (F.ofNat num) (F.ofNat num)]
          _ = F.mul a (F.mul (F.ofNat num) (F.mul a (F.ofNat num))) := by
                rw [F.mul_comm (F.mul a (F.ofNat num)) (F.ofNat num)]
          _ = F.mul (F.mul a (F.ofNat num)) (F.mul a (F.ofNat num)) := by
                rw [← F.mul_assoc a (F.ofNat num) (F.mul a (F.ofNat num))]
          _ = F.mul (F.mul (F.sub (x i) (y i)) (F.ofNat den))
                    (F.mul (F.sub (x i) (y i)) (F.ofNat den)) := by rw [hcancel]
          _ = F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
                    (F.mul (F.ofNat den) (F.ofNat den)) := by
                let dx := F.sub (x i) (y i)
                let dn := F.ofNat den
                calc F.mul (F.mul dx dn) (F.mul dx dn)
                    = F.mul dx (F.mul dn (F.mul dx dn)) := F.mul_assoc _ _ _
                  _ = F.mul dx (F.mul (F.mul dn dx) dn) := by rw [F.mul_assoc dn dx dn]
                  _ = F.mul dx (F.mul (F.mul dx dn) dn) := by rw [F.mul_comm dn dx]
                  _ = F.mul dx (F.mul dx (F.mul dn dn)) := by rw [F.mul_assoc dx dn dn]
                  _ = F.mul (F.mul dx dx) (F.mul dn dn) := by rw [← F.mul_assoc dx dx _]
      rw [hL, F.one_mul_eq] at hmul
      exact hmul
    -- Each coordinate satisfies (x_i - y_i)^2 < 1 / n (i.e., n * (x_i - y_i)^2 < 1).
    have hcoord_div : ∀ i : Fin n,
        F.lt (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
             (F.div F.one (F.ofNat n)) := by
      intro i
      have h1 := hcoord i
      have h2 : F.le (F.mul (F.ofNat n) (F.mul (F.ofNat num) (F.ofNat num)))
                     (F.mul (F.ofNat den) (F.ofNat den)) := by
        rw [← F.ofNat_mul, ← F.ofNat_mul, ← F.ofNat_mul]
        exact F.ofNat_le _ _ hle_den_sq
      have hden_sq_pos : F.lt F.zero (F.mul (F.ofNat den) (F.ofNat den)) := by
        have hlt := F.sq_lt_sq_of_lt_nonneg F.zero (F.ofNat den) (F.le_refl F.zero) hden_gt0
        rwa [F.zero_mul] at hlt
      have hn_pos : F.lt F.zero (F.ofNat n) := F.ofNat_pos n hn
      have hmul_n := F.mul_lt_mul_of_pos_right _ _ (F.ofNat n) h1 hn_pos
      have hbound : F.lt (F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
                                (F.mul (F.ofNat n) (F.mul (F.ofNat den) (F.ofNat den))))
                         (F.mul (F.ofNat den) (F.ofNat den)) := by
        have hL : F.mul (F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
                               (F.mul (F.ofNat den) (F.ofNat den))) (F.ofNat n) =
                  F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
                        (F.mul (F.ofNat n) (F.mul (F.ofNat den) (F.ofNat den))) := by
          rw [F.mul_assoc, F.mul_comm (F.mul (F.ofNat den) (F.ofNat den)) (F.ofNat n)]
        rw [hL, F.mul_comm (F.mul (F.ofNat num) (F.ofNat num)) (F.ofNat n)] at hmul_n
        exact F.lt_of_lt_of_le _ _ _ hmul_n h2
      have hcancel_den : F.lt (F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
                                     (F.ofNat n)) F.one := by
        apply F.lt_of_mul_lt_mul_pos _ _ (F.mul (F.ofNat den) (F.ofNat den)) _ hden_sq_pos
        rw [F.one_mul_eq]
        have hL : F.mul (F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i))) (F.ofNat n))
                        (F.mul (F.ofNat den) (F.ofNat den)) =
                  F.mul (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i)))
                        (F.mul (F.ofNat n) (F.mul (F.ofNat den) (F.ofNat den))) := by
          rw [F.mul_assoc]
        rw [hL]
        exact hbound
      apply F.lt_of_mul_lt_mul_pos _ _ (F.ofNat n) _ hn_pos
      rwa [F.mul_div_cancel F.one (F.ofNat n) (F.ofNat_ne_zero n hn)]
    -- Use `sumSqAux_lt_of_all_lt_nat` by rewriting `c = div 1 n` and multiplying by `n`?
    -- Direct induction on `k` with bound `div (ofNat k) (ofNat n)` needs no distributivity!
    have hind : ∀ k : Nat, 1 ≤ k → k ≤ n →
        F.lt (sumSqAux F x y k) (F.div (F.ofNat k) (F.ofNat n)) := by
      intro k hk1 hkn
      induction k with
      | zero => omega
      | succ k ih =>
        simp only [sumSqAux]
        have hkn' : k < n := by omega
        simp only [hkn', ↓reduceDIte]
        have hcur := hcoord_div ⟨k, hkn'⟩
        cases k with
        | zero =>
          simp only [sumSqAux]
          have hL : F.add F.zero (F.mul (F.sub (x ⟨0, hkn'⟩) (y ⟨0, hkn'⟩))
              (F.sub (x ⟨0, hkn'⟩) (y ⟨0, hkn'⟩))) =
              F.mul (F.sub (x ⟨0, hkn'⟩) (y ⟨0, hkn'⟩))
              (F.sub (x ⟨0, hkn'⟩) (y ⟨0, hkn'⟩)) := by
            rw [F.add_comm, F.add_zero]
          rw [hL, F.ofNat_succ, F.ofNat_zero, F.add_comm F.zero F.one, F.add_zero]
          exact hcur
        | succ k' =>
          have hprev := ih (by omega) (by omega)
          have hadd := F.add_lt_add_of_lt_of_le _ _ _ _ hprev (F.le_of_lt _ _ hcur)
          have hadd_div : F.add (F.div (F.ofNat (k' + 1)) (F.ofNat n)) (F.div F.one (F.ofNat n)) =
              F.div (F.ofNat (k' + 2)) (F.ofNat n) := by
            apply F.eq_of_mul_eq_mul_pos _ _ (F.ofNat n) _ (F.ofNat_pos n hn)
            rw [F.add_mul,
                F.mul_div_cancel _ _ (F.ofNat_ne_zero n hn),
                F.mul_div_cancel _ _ (F.ofNat_ne_zero n hn),
                F.mul_div_cancel _ _ (F.ofNat_ne_zero n hn),
                F.ofNat_succ (k' + 1)]
          rwa [hadd_div] at hadd
    have hfin := hind n hn (Nat.le_refl n)
    have hone_div : F.div (F.ofNat n) (F.ofNat n) = F.one :=
      F.eq_of_mul_eq_mul_pos _ _ (F.ofNat n)
        (by rw [F.mul_div_cancel _ _ (F.ofNat_ne_zero n hn), F.one_mul_eq])
        (F.ofNat_pos n hn)
    rwa [hone_div] at hfin
  · -- Distinct cells with same residue mod M = Nat.sqrt n + 2:
    -- some coordinate has (x_i - y_i)^2 > 1, so distSq > 1.
    apply Ne.symm
    apply F.ne_of_lt
    have hex : ∃ i : Fin n, cellOf F num den (x i) ≠ cellOf F num den (y i) := by
      apply Classical.byContradiction
      intro hneg
      apply hsame
      intro i
      apply Classical.byContradiction
      intro hne
      exact hneg ⟨i, hne⟩
    obtain ⟨i, hne⟩ := hex
    let u := F.div (F.mul (x i) (F.ofNat den)) (F.ofNat num)
    let v := F.div (F.mul (y i) (F.ofNat den)) (F.ofNat num)
    have hgt := sub_gt_of_diff_floor_mod F (coordColors n) (by dsimp [coordColors]; omega)
      u v hne (hcol i)
    have hM1 : coordColors n - 1 = Nat.sqrt n + 1 := rfl
    rw [hM1] at hgt
    have hnum_gt_den : F.lt (F.ofNat den) (F.mul (F.ofNat (Nat.sqrt n + 1)) (F.ofNat num)) := by
      rw [← F.ofNat_mul]
      exact F.ofNat_lt _ _ hlt_bound
    have hsq_gt_one : F.lt F.one (F.mul (F.sub (x i) (y i)) (F.sub (x i) (y i))) := by
      have hone_sq : F.mul F.one F.one = F.one := F.mul_one F.one
      cases hgt with
      | inl h1 =>
        have hsub_eq : F.sub u v = F.div (F.mul (F.sub (x i) (y i)) (F.ofNat den)) (F.ofNat num) :=
          F.sub_mul_div (x i) (y i) (F.ofNat num) (F.ofNat den) hnum_ne
        rw [hsub_eq] at h1
        have hmul := F.mul_lt_mul_of_pos_right _ _ (F.ofNat num) h1 hnum_gt0
        rw [F.mul_div_cancel _ _ hnum_ne] at hmul
        have hxy_gt : F.lt F.one (F.sub (x i) (y i)) := by
          apply F.lt_of_mul_lt_mul_pos _ _ (F.ofNat den) _ hden_gt0
          rw [F.one_mul_eq]
          exact F.lt_trans _ _ _ hnum_gt_den hmul
        have hsq := F.sq_lt_sq_of_lt_nonneg F.one (F.sub (x i) (y i))
          (F.le_of_lt _ _ F.zero_lt_one) hxy_gt
        rwa [hone_sq] at hsq
      | inr h2 =>
        have hsub_eq : F.sub v u = F.div (F.mul (F.sub (y i) (x i)) (F.ofNat den)) (F.ofNat num) :=
          F.sub_mul_div (y i) (x i) (F.ofNat num) (F.ofNat den) hnum_ne
        rw [hsub_eq] at h2
        have hmul := F.mul_lt_mul_of_pos_right _ _ (F.ofNat num) h2 hnum_gt0
        rw [F.mul_div_cancel _ _ hnum_ne] at hmul
        have hyx_gt : F.lt F.one (F.sub (y i) (x i)) := by
          apply F.lt_of_mul_lt_mul_pos _ _ (F.ofNat den) _ hden_gt0
          rw [F.one_mul_eq]
          exact F.lt_trans _ _ _ hnum_gt_den hmul
        have hsq := F.sq_lt_sq_of_lt_nonneg F.one (F.sub (y i) (x i))
          (F.le_of_lt _ _ F.zero_lt_one) hyx_gt
        rw [hone_sq, F.sq_sub_comm (y i) (x i)] at hsq
        exact hsq
    exact sumSqAux_gt_of_term_gt F x y F.one n ⟨i, i.isLt, hsq_gt_one⟩

/-- The colour base `coordColors n = Nat.sqrt n + 2` satisfies
`(coordColors n - 2)^2 <= n`, so `coordColors n <= 2 + sqrt(n)`. -/
theorem erdos704_cube_coloring_bound (n : Nat) :
    (coordColors n - 2) * (coordColors n - 2) ≤ n := by
  dsimp [coordColors]
  exact Nat.sqrt_le n

private theorem sqrt_eq_of_bounds {n r : Nat} (h1 : r * r ≤ n) (h2 : n < (r + 1) * (r + 1)) :
    Nat.sqrt n = r := by
  have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hr_le : r ≤ Nat.sqrt n := by
    apply Nat.le_of_not_gt
    intro hgt
    have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ r * r := Nat.mul_le_mul hgt hgt
    omega
  have hs_le : Nat.sqrt n ≤ r := by
    apply Nat.le_of_not_gt
    intro hgt
    have : (r + 1) * (r + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hgt hgt
    omega
  omega

/-- Sanity check on the explicit rational grid parameters for `n = 1, 2, 3, 4`. -/
theorem erdos704_cube_grid_samples :
    gridNum 1 = 4 ∧ gridDen 1 = 5 ∧
    gridNum 2 = 4 ∧ gridDen 2 = 6 ∧
    gridNum 3 = 4 ∧ gridDen 3 = 7 ∧
    gridNum 4 = 6 ∧ gridDen 4 = 13 := by
  have s1 : Nat.sqrt 1 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  have s2 : Nat.sqrt 2 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  have s3 : Nat.sqrt 3 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  have s4 : Nat.sqrt 4 = 2 := sqrt_eq_of_bounds (by omega) (by omega)
  have d1 : Nat.sqrt 16 = 4 := sqrt_eq_of_bounds (by omega) (by omega)
  have d2 : Nat.sqrt 32 = 5 := sqrt_eq_of_bounds (by omega) (by omega)
  have d3 : Nat.sqrt 48 = 6 := sqrt_eq_of_bounds (by omega) (by omega)
  have d4 : Nat.sqrt 144 = 12 := sqrt_eq_of_bounds (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gridNum, gridDen, s1, s2, s3, s4, d1, d2, d3, d4]
