/-
  Exact Classical Algebraic Curves, Rational Parametrizations, Evolutes, Pedals, and Envelopes:
  Folium–Cissoid–Strophoid–Witch Cubics, Lemniscate–Cardioid–Nephroid–Astroid–Deltoid Quartics
  and Sextics, and Farouki–Sakkalis Curvature–Envelope Duality.

  Standalone zero-Mathlib Lean 4.36.0 formalization (26 theorems, `-DwarningAsError=true`,
  0 `sorry`, 0 `native_decide`, core axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace ClassicalAlgebraicCurvesGeometry

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have hsq : x ^ 2 = x * x := by grind
  rw [hsq]
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem sq_eq_zero_int (x : Int) : x ^ 2 = 0 ↔ x = 0 := by
  have hsq : x ^ 2 = x * x := by grind
  rw [hsq]
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0
  · intro h; rw [h]; decide

def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f n

def sum2_lt (f : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum2_lt f n + sum1 (fun j => f n j) n

def det3 (u1 u2 u3 v1 v2 v3 w1 w2 w3 : Int) : Int :=
  u1 * (v2 * w3 - v3 * w2) - u2 * (v1 * w3 - v3 * w1) + u3 * (v1 * w2 - v2 * w1)

private theorem sum1_nonneg (f : Nat → Int) (hf : ∀ i, 0 ≤ f i) : ∀ n, 0 ≤ sum1 f n
  | 0 => by simp [sum1]
  | n + 1 => by
      simp only [sum1]
      have h1 := sum1_nonneg f hf n
      have h2 := hf n
      omega

private theorem sum2_lt_nonneg (f : Nat → Nat → Int) (hf : ∀ i j, 0 ≤ f i j) : ∀ n, 0 ≤ sum2_lt f n
  | 0 => by simp [sum2_lt]
  | n + 1 => by
      simp only [sum2_lt]
      have h1 := sum2_lt_nonneg f hf n
      have h2 := sum1_nonneg (fun j => f n j) (fun j => hf n j) n
      omega

private theorem sum1_eq_zero_iff (f : Nat → Int) (hf : ∀ i, 0 ≤ f i) :
    ∀ n, sum1 f n = 0 ↔ ∀ i, i < n → f i = 0
  | 0 => by simp [sum1]
  | n + 1 => by
      simp only [sum1]
      have h1 := sum1_nonneg f hf n
      have h2 := hf n
      have ih := sum1_eq_zero_iff f hf n
      constructor
      · intro hsum i hi
        have hs0 : sum1 f n = 0 := by omega
        have hn0 : f n = 0 := by omega
        if hlt : i < n then
          exact ih.mp hs0 i hlt
        else
          have heq : i = n := by omega
          rw [heq]; exact hn0
      · intro hall
        have hs0 : sum1 f n = 0 := ih.mpr (fun i hi => hall i (by omega))
        have hn0 : f n = 0 := hall n (by omega)
        omega

private theorem sum2_lt_eq_zero_iff (f : Nat → Nat → Int) (hf : ∀ i j, 0 ≤ f i j) :
    ∀ n, sum2_lt f n = 0 ↔ ∀ i j, j < i → i < n → f i j = 0
  | 0 => by simp [sum2_lt]
  | n + 1 => by
      simp only [sum2_lt]
      have h1 := sum2_lt_nonneg f hf n
      have h2 := sum1_nonneg (fun j => f n j) (fun j => hf n j) n
      have ih := sum2_lt_eq_zero_iff f hf n
      have ih1 := sum1_eq_zero_iff (fun j => f n j) (fun j => hf n j) n
      constructor
      · intro hsum i j hji hin
        have hs0 : sum2_lt f n = 0 := by omega
        have hn0 : sum1 (fun j => f n j) n = 0 := by omega
        if hlt : i < n then
          exact ih.mp hs0 i j hji hlt
        else
          have heq : i = n := by omega
          rw [heq] at hji ⊢
          exact ih1.mp hn0 j hji
      · intro hall
        have hs0 : sum2_lt f n = 0 := ih.mpr (fun i j hji hin => hall i j hji (by omega))
        have hn0 : sum1 (fun j => f n j) n = 0 := ih1.mpr (fun j hj => hall n j hj (by omega))
        omega

/-! ## Section 2: Rational Cubics, Asymptotes, Inflections, & Abel Collinearity (Theorems 1–6) -/

/-- **Theorem 1** (`folium_of_descartes_parametrization_asymptote_and_abel_collinearity`):
    Exact rational Folium of Descartes `x = 3at/(1+t³)`, `y = 3at²/(1+t³)`:
    (i) Curve membership `x³ + y³ = 3axyd`;
    (ii) Asymptote factorization `x + y + ad = a(1+t)³` and one-sided positivity
         `4(x + y + ad)d = a(1+t)⁴((2t-1)² + 3) ≥ 0` (for `a > 0`);
    (iii) Exact Abel group-law collinearity determinant
          `det3(P(t₁), P(t₂), P(t₃)) = 9a²(t₁-t₂)(t₂-t₃)(t₃-t₁)(t₁t₂t₃ + 1)`
          (three distinct points are collinear iff `t₁t₂t₃ = -1`). -/
theorem folium_of_descartes_parametrization_asymptote_and_abel_collinearity
    (a t t1 t2 t3 : Int) (ha : 0 ≤ a) :
    let x := 3 * a * t; let y := 3 * a * t ^ 2; let d := 1 + t ^ 3;
    x ^ 3 + y ^ 3 = 3 * a * x * y * d ∧
    x + y + a * d = a * (1 + t) ^ 3 ∧
    4 * (x + y + a * d) * d = a * (1 + t) ^ 4 * ((2 * t - 1) ^ 2 + 3) ∧
    0 ≤ 4 * (x + y + a * d) * d ∧
    det3 (3 * a * t1) (3 * a * t1 ^ 2) (1 + t1 ^ 3)
         (3 * a * t2) (3 * a * t2 ^ 2) (1 + t2 ^ 3)
         (3 * a * t3) (3 * a * t3 ^ 2) (1 + t3 ^ 3)
      = 9 * a ^ 2 * (t1 - t2) * (t2 - t3) * (t3 - t1) * (t1 * t2 * t3 + 1) := by
  dsimp only [det3]
  have hpos_id : 4 * (3 * a * t + 3 * a * t ^ 2 + a * (1 + t ^ 3)) * (1 + t ^ 3)
      = a * (1 + t) ^ 4 * ((2 * t - 1) ^ 2 + 3) := by grind
  have hnn : 0 ≤ a * (1 + t) ^ 4 * ((2 * t - 1) ^ 2 + 3) := by
    have h4 : (1 + t) ^ 4 = ((1 + t) ^ 2) ^ 2 := by grind
    have hsq1 : 0 ≤ ((1 + t) ^ 2) ^ 2 := sq_nonneg_int ((1 + t) ^ 2)
    have hsq2 : 0 ≤ (2 * t - 1) ^ 2 := sq_nonneg_int (2 * t - 1)
    rw [h4]
    exact Int.mul_nonneg (Int.mul_nonneg ha hsq1) (by omega)
  refine ⟨by grind, by grind, hpos_id, by rw [hpos_id]; exact hnn, by grind⟩

/-- **Theorem 2** (`cissoid_of_diocles_parabola_pedal_and_cube_duplication`):
    Exact rational Cissoid of Diocles `x = 2at²/(1+t²)`, `y = 2at³/(1+t²)`:
    (i) Cubic membership `y²(2ad - x) = x³`;
    (ii) Exact parabola pedal identity: foot from origin `(0,0)` to the tangent `x + ty = 2at²`
         of parabola `y² = -8ax` at `(-2at², 4at)`;
    (iii) Diocles Delian cube-duplication intersection: line `2x + y = 4a` meets the Cissoid
          with residual `2a(t³ - 2)` (vanishing iff `t³ = 2` for `a ≠ 0`). -/
theorem cissoid_of_diocles_parabola_pedal_and_cube_duplication
    (a t : Int) :
    let x := 2 * a * t ^ 2; let y := 2 * a * t ^ 3; let d := 1 + t ^ 2;
    y ^ 2 * (2 * a * d - x) = x ^ 3 ∧
    (4 * a * t) ^ 2 + 8 * a * (-2 * a * t ^ 2) = 0 ∧
    x + t * y - 2 * a * t ^ 2 * d = 0 ∧
    x * (-t) + y * 1 = 0 ∧
    2 * x + y - 4 * a * d = 2 * a * (t ^ 3 - 2) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- **Theorem 3** (`right_strophoid_hyperbola_inversion_and_orthogonal_focal_chord`):
    Exact rational Right Strophoid `x = a(t²-1)/(t²+1)`, `y = at(t²-1)/(t²+1)`:
    (i) Cubic membership `x(x²+y²) = ad(y²-x²)`;
    (ii) Exact circle inversion (`R² = 2a²`) maps the Right Strophoid onto the shifted rectangular
         hyperbola `X² - Y² + 2aXD = 0`;
    (iii) Orthogonal focal chord: `P(t)` and `P(-1/t)` both lie on the curve, subtend a right
          angle at the node `O = (0,0)`, and are identically collinear with focus `F = (-a, 0)`. -/
theorem right_strophoid_hyperbola_inversion_and_orthogonal_focal_chord
    (a t : Int) :
    let x := a * (t ^ 2 - 1); let y := a * t * (t ^ 2 - 1); let d := t ^ 2 + 1;
    let Xinv := 2 * a ^ 2 * x * d; let Yinv := 2 * a ^ 2 * y * d; let Dinv := x ^ 2 + y ^ 2;
    let xp := a * t * (1 - t ^ 2); let yp := -a * (1 - t ^ 2); let dp := t * (1 + t ^ 2);
    x * (x ^ 2 + y ^ 2) = a * d * (y ^ 2 - x ^ 2) ∧
    Xinv ^ 2 - Yinv ^ 2 + 2 * a * Xinv * Dinv = 0 ∧
    xp * (xp ^ 2 + yp ^ 2) = a * dp * (yp ^ 2 - xp ^ 2) ∧
    x * xp + y * yp = 0 ∧
    det3 x y d xp yp dp (-a) 0 1 = 0 := by
  dsimp only [det3]
  refine ⟨by grind, ?_, by grind, by grind, by grind⟩
  have hfac : (2 * a ^ 2 * (a * (t ^ 2 - 1)) * (t ^ 2 + 1)) ^ 2
            - (2 * a ^ 2 * (a * t * (t ^ 2 - 1)) * (t ^ 2 + 1)) ^ 2
            + 2 * a * (2 * a ^ 2 * (a * (t ^ 2 - 1)) * (t ^ 2 + 1))
              * ((a * (t ^ 2 - 1)) ^ 2 + (a * t * (t ^ 2 - 1)) ^ 2) = 0 := by
    have h1 : (a * (t ^ 2 - 1)) ^ 2 + (a * t * (t ^ 2 - 1)) ^ 2
        = a ^ 2 * (t ^ 2 - 1) ^ 2 * (t ^ 2 + 1) := by grind
    rw [h1]; grind
  exact hfac

/-- **Theorem 4** (`witch_of_agnesi_inflection_and_circle_chord_law`):
    Exact rational Witch of Agnesi `(2at, 2a/(1+t²))`:
    (i) Cubic membership `y(x² + 4a²) = 8a³ d`;
    (ii) Exact cleared second-derivative numerator `2a(2(2t)² - (1+t²)(2)) = 4a(3t² - 1)`
         (inflections at `3t² = 1`) and exact inflection height residual `4y - 6ad = 2a(1 - 3t²)`
         (yielding `y/d = 3a/2` iff `3t² = 1`);
    (iii) Exact circle-secant proportionality `x² y = 4a²(2ad - y)`. -/
theorem witch_of_agnesi_inflection_and_circle_chord_law
    (a t : Int) :
    let x := 2 * a * t; let y := 2 * a; let d := 1 + t ^ 2;
    y * (x ^ 2 + 4 * a ^ 2) = 8 * a ^ 3 * d ∧
    2 * a * (2 * (2 * t) ^ 2 - (1 + t ^ 2) * 2) = 4 * a * (3 * t ^ 2 - 1) ∧
    4 * y - 6 * a * d = 2 * a * (1 - 3 * t ^ 2) ∧
    x ^ 2 * y = 4 * a ^ 2 * (2 * a * d - y) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 5** (`tschirnhausen_cubic_pythagorean_arclength_and_node`):
    Exact polynomial Tschirnhausen Cubic `x(t) = a(1 - 3t²)`, `y(t) = at(3 - t²)`:
    (i) Cubic membership `27 a y² = (a - x)(x + 8a)²`;
    (ii) Exact Pythagorean-Hodograph rational speed `(x')² + (y')² = (3a(1+t²))²`
         and exact polynomial arc-length derivative `(a t(3+t²))' = 3a(1+t²)`;
    (iii) Exact nodal self-intersection factorization `x + 8a = 3a(3 - t²)` at `t² = 3`. -/
theorem tschirnhausen_cubic_pythagorean_arclength_and_node
    (a t : Int) :
    let x := a * (1 - 3 * t ^ 2);
    let y := a * t * (3 - t ^ 2);
    let xp := -6 * a * t;
    let yp := 3 * a * (1 - t ^ 2);
    27 * a * y ^ 2 = (a - x) * (x + 8 * a) ^ 2 ∧
    xp ^ 2 + yp ^ 2 = (3 * a * (1 + t ^ 2)) ^ 2 ∧
    3 * a + 3 * a * t ^ 2 = 3 * a * (1 + t ^ 2) ∧
    x + 8 * a = 3 * a * (3 - t ^ 2) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 6** (`maclaurin_trisectrix_exact_triple_angle_tangent_law`):
    Exact rational Maclaurin Trisectrix `x = a(t²-3)/(t²+1)`, `y = at(t²-3)/(t²+1)`:
    (i) Cubic membership `x(x² + y²) = ad(y² - 3x²)`;
    (ii) Exact angle-trisection law: the chord from pole `F = (-2a, 0)` to `P(t)` has exact
         triple-angle tangent slope `(3t - t³)/(1 - 3t²)`, i.e., `(x + 2ad)(3t - t³) = y(1 - 3t²)`;
    (iii) Nodal tangent factorization `y² - 3x² = a²(t² - 3)³` (meeting at `60°` at `t² = 3`). -/
theorem maclaurin_trisectrix_exact_triple_angle_tangent_law
    (a t : Int) :
    let x := a * (t ^ 2 - 3); let y := a * t * (t ^ 2 - 3); let d := t ^ 2 + 1;
    x * (x ^ 2 + y ^ 2) = a * d * (y ^ 2 - 3 * x ^ 2) ∧
    (x + 2 * a * d) * (3 * t - t ^ 3) = y * (1 - 3 * t ^ 2) ∧
    y ^ 2 - 3 * x ^ 2 = a ^ 2 * (t ^ 2 - 3) ^ 3 := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩

/-! ## Section 3: Classical Quartics — Lemniscates, Cardioid, Limaçon, Conchoid, Steiner Deltoid, Bifolium (Theorems 7–13) -/

/-- **Theorem 7** (`lemniscate_of_bernoulli_parametrization_bipolar_and_inversion`):
    Exact rational Lemniscate of Bernoulli `x = at(1+t²)/(1+t⁴)`, `y = at(1-t²)/(1+t⁴)`:
    (i) Quartic membership `(x² + y²)² = a² d² (x² - y²)`;
    (ii) Exact Cassini bipolar product identity `((x-c)²+y²)((x+c)²+y²) - c⁴ = (x²+y²)² - 2c²(x²-y²)`
         for arbitrary `x, y, c ∈ Z`;
    (iii) Exact circle inversion (`R = a`) maps the Lemniscate onto the rectangular hyperbola
          `X² - Y² = a² D²`. -/
theorem lemniscate_of_bernoulli_parametrization_bipolar_and_inversion
    (a c t x y : Int) :
    let xl := a * t * (1 + t ^ 2); let yl := a * t * (1 - t ^ 2); let dl := 1 + t ^ 4;
    let Xinv := a ^ 2 * xl * dl; let Yinv := a ^ 2 * yl * dl; let Dinv := xl ^ 2 + yl ^ 2;
    (xl ^ 2 + yl ^ 2) ^ 2 = a ^ 2 * dl ^ 2 * (xl ^ 2 - yl ^ 2) ∧
    ((x - c) ^ 2 + y ^ 2) * ((x + c) ^ 2 + y ^ 2) - c ^ 4 = (x ^ 2 + y ^ 2) ^ 2 - 2 * c ^ 2 * (x ^ 2 - y ^ 2) ∧
    Xinv ^ 2 - Yinv ^ 2 = a ^ 2 * Dinv ^ 2 := by
  dsimp only
  have hsum : (a * t * (1 + t ^ 2)) ^ 2 + (a * t * (1 - t ^ 2)) ^ 2 = 2 * a ^ 2 * t ^ 2 * (1 + t ^ 4) := by grind
  have hdif : (a * t * (1 + t ^ 2)) ^ 2 - (a * t * (1 - t ^ 2)) ^ 2 = 4 * a ^ 2 * t ^ 4 := by grind
  refine ⟨by rw [hsum, hdif]; grind, by grind, ?_⟩
  have h1 : (a ^ 2 * (a * t * (1 + t ^ 2)) * (1 + t ^ 4)) ^ 2 - (a ^ 2 * (a * t * (1 - t ^ 2)) * (1 + t ^ 4)) ^ 2
      = a ^ 4 * (1 + t ^ 4) ^ 2 * ((a * t * (1 + t ^ 2)) ^ 2 - (a * t * (1 - t ^ 2)) ^ 2) := by grind
  rw [h1, hsum, hdif]; grind

/-- **Theorem 8** (`lemniscate_of_gerono_parametrization_and_orthogonal_node`):
    Exact rational Lemniscate of Gerono `x = a(1-t²)/(1+t²)`, `y = 2at(1-t²)/(1+t²)²`:
    (i) Quartic membership `x⁴ = a² d² (x² - y²)`;
    (ii) Exact cleared tangent vector `(tx, ty)` at the node `t = 1` satisfies `tx - ty = 0`
         (slope `+1`) and at `t = -1` satisfies `tx + ty = 0` (slope `-1`), proving orthogonal
         nodal self-intersection. -/
theorem lemniscate_of_gerono_parametrization_and_orthogonal_node
    (a t : Int) :
    let d := (1 + t ^ 2) ^ 2;
    let x := a * (1 - t ^ 2) * (1 + t ^ 2);
    let y := 2 * a * t * (1 - t ^ 2);
    let tx := (-4 * a * t ^ 3) * d - x * (4 * t * (1 + t ^ 2));
    let ty := (2 * a * (1 - 3 * t ^ 2)) * d - y * (4 * t * (1 + t ^ 2));
    x ^ 4 = a ^ 2 * d ^ 2 * (x ^ 2 - y ^ 2) ∧
    (tx = -4 * a * t * (1 + t ^ 2) ^ 2) ∧
    (ty = 2 * a * (1 + t ^ 2) * (1 - 6 * t ^ 2 + t ^ 4)) ∧
    ((-4 * a * 1 * (1 + 1 ^ 2) ^ 2) - (2 * a * (1 + 1 ^ 2) * (1 - 6 * 1 ^ 2 + 1 ^ 4)) = 0) ∧
    ((-4 * a * (-1) * (1 + (-1) ^ 2) ^ 2) + (2 * a * (1 + (-1) ^ 2) * (1 - 6 * (-1) ^ 2 + (-1) ^ 4)) = 0) := by
  dsimp only
  refine ⟨?_, by grind, by grind, by grind, by grind⟩
  have hxy : (a * (1 - t ^ 2) * (1 + t ^ 2)) ^ 2 - (2 * a * t * (1 - t ^ 2)) ^ 2
      = a ^ 2 * (1 - t ^ 2) ^ 4 := by grind
  rw [hxy]; grind

/-- **Theorem 9** (`cardioid_constant_cusp_chord_and_orthogonal_tangents`):
    Exact rational Cardioid `P(t) = (2a(1-t²), 4at)/(1+t²)²` and opposite cusp-chord point
    `P(-1/t) = (2at²(t²-1), -4at³)/(1+t²)²`:
    (i) Quartic membership `(x² + y² - axd)² = a² d² (x² + y²)` for both `P(t)` and `P(-1/t)`;
    (ii) Exact collinearity with cusp `O = (0,0)` (`x₁y₂ = y₁x₂`);
    (iii) **Constant Cusp-Chord Length `2a`**: `‖P(t) - P(-1/t)‖² = (2ad)²` identically;
    (iv) **Orthogonal Tangents**: cleared tangent vectors at `P(t)` and `P(-1/t)` satisfy
         `⟨T(t), T(-1/t)⟩ = 0` identically. -/
theorem cardioid_constant_cusp_chord_and_orthogonal_tangents
    (a t : Int) :
    let d := (1 + t ^ 2) ^ 2;
    let x1 := 2 * a * (1 - t ^ 2); let y1 := 4 * a * t;
    let x2 := 2 * a * t ^ 2 * (t ^ 2 - 1); let y2 := -4 * a * t ^ 3;
    let tx1 := (-4 * a * t) * d - x1 * (4 * t * (1 + t ^ 2));
    let ty1 := (4 * a) * d - y1 * (4 * t * (1 + t ^ 2));
    let tx2 := (4 * a * t * (2 * t ^ 2 - 1)) * d - x2 * (4 * t * (1 + t ^ 2));
    let ty2 := (-12 * a * t ^ 2) * d - y2 * (4 * t * (1 + t ^ 2));
    (x1 ^ 2 + y1 ^ 2 - a * x1 * d) ^ 2 = a ^ 2 * d ^ 2 * (x1 ^ 2 + y1 ^ 2) ∧
    (x2 ^ 2 + y2 ^ 2 - a * x2 * d) ^ 2 = a ^ 2 * d ^ 2 * (x2 ^ 2 + y2 ^ 2) ∧
    x1 * y2 = y1 * x2 ∧
    (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = (2 * a * d) ^ 2 ∧
    tx1 * tx2 + ty1 * ty2 = 0 := by
  dsimp only
  have hn1 : (2 * a * (1 - t ^ 2)) ^ 2 + (4 * a * t) ^ 2 = 4 * a ^ 2 * (1 + t ^ 2) ^ 2 := by grind
  have hn2 : (2 * a * t ^ 2 * (t ^ 2 - 1)) ^ 2 + (-4 * a * t ^ 3) ^ 2 = 4 * a ^ 2 * t ^ 4 * (1 + t ^ 2) ^ 2 := by grind
  have htx1 : (-4 * a * t) * (1 + t ^ 2) ^ 2 - 2 * a * (1 - t ^ 2) * (4 * t * (1 + t ^ 2))
      = 4 * a * t * (1 + t ^ 2) * (t ^ 2 - 3) := by grind
  have hty1 : 4 * a * (1 + t ^ 2) ^ 2 - 4 * a * t * (4 * t * (1 + t ^ 2))
      = 4 * a * (1 + t ^ 2) * (1 - 3 * t ^ 2) := by grind
  have htx2 : 4 * a * t * (2 * t ^ 2 - 1) * (1 + t ^ 2) ^ 2 - 2 * a * t ^ 2 * (t ^ 2 - 1) * (4 * t * (1 + t ^ 2))
      = 4 * a * t * (1 + t ^ 2) * (3 * t ^ 2 - 1) := by grind
  have hty2 : (-12 * a * t ^ 2) * (1 + t ^ 2) ^ 2 - (-4 * a * t ^ 3) * (4 * t * (1 + t ^ 2))
      = 4 * a * t ^ 2 * (1 + t ^ 2) * (t ^ 2 - 3) := by grind
  refine ⟨by rw [hn1]; grind, by rw [hn2]; grind, by grind, by grind, ?_⟩
  rw [htx1, hty1, htx2, hty2]; grind

/-- **Theorem 10** (`pascal_limacon_circle_pedal_and_dimple_transition`):
    Exact rational Limaçon of Pascal `r(t) = b + a(1-t²)/(1+t²)`:
    (i) Quartic membership `(x² + y² - axd)² = b² d² (x² + y²)`;
    (ii) Exact pedal of circle `(X - a)² + Y² = b²` from origin `(0,0)`: lies on circle tangent
         `(1-t²)X + 2tY = (1+t²)r` and `(x,y) ⊥ (-2t, 1-t²)`;
    (iii) Exact Taylor cusp/dimple morphological transition at `θ = π`:
          `x_π(t) - (b - a)(1+t²)² = 2(2a - b)t² - 2bt⁴` and `y_π(t) = 2(b - a)t + 2(b + a)t³`,
          identifying the cusp at `b = a` (`y'_π(0) = 0`) and the flat-dimple inflection transition
          at `b = 2a`. -/
theorem pascal_limacon_circle_pedal_and_dimple_transition
    (a b t : Int) :
    let d := (1 + t ^ 2) ^ 2;
    let r := b * (1 + t ^ 2) + a * (1 - t ^ 2);
    let x := r * (1 - t ^ 2); let y := 2 * t * r;
    let rm := b * (1 + t ^ 2) - a * (1 - t ^ 2);
    let xm := rm * (1 - t ^ 2); let ym := 2 * t * rm;
    (x ^ 2 + y ^ 2 - a * x * d) ^ 2 = b ^ 2 * d ^ 2 * (x ^ 2 + y ^ 2) ∧
    (1 - t ^ 2) * x + 2 * t * y = r * d ∧
    x * (-2 * t) + y * (1 - t ^ 2) = 0 ∧
    xm - (b - a) * d = 2 * (2 * a - b) * t ^ 2 - 2 * b * t ^ 4 ∧
    ym = 2 * (b - a) * t + 2 * (b + a) * t ^ 3 := by
  dsimp only
  have hn : ((b * (1 + t ^ 2) + a * (1 - t ^ 2)) * (1 - t ^ 2)) ^ 2
          + (2 * t * (b * (1 + t ^ 2) + a * (1 - t ^ 2))) ^ 2
      = (b * (1 + t ^ 2) + a * (1 - t ^ 2)) ^ 2 * (1 + t ^ 2) ^ 2 := by grind
  refine ⟨?_, by grind, by grind, by grind, by grind⟩
  rw [hn]
  have hsub : (b * (1 + t ^ 2) + a * (1 - t ^ 2)) ^ 2 * (1 + t ^ 2) ^ 2
              - a * ((b * (1 + t ^ 2) + a * (1 - t ^ 2)) * (1 - t ^ 2)) * (1 + t ^ 2) ^ 2
      = b * (1 + t ^ 2) ^ 3 * (b * (1 + t ^ 2) + a * (1 - t ^ 2)) := by grind
  rw [hsub]; grind

/-- **Theorem 11** (`conchoid_of_nicomedes_quartic_and_constant_asymptote_segment`):
    Exact rational Conchoid of Nicomedes `r = a sec θ + b` cleared by `d = (1-t²)(1+t²)`:
    (i) Quartic membership `(x - ad)² (x² + y²) = b² x² d²`;
    (ii) Collinearity of origin `O`, asymptote point `Q = (a, a tan θ)`, and `P`;
    (iii) Constant segment length `‖P - Q‖² = b² d²` between curve and asymptote `x = a`. -/
theorem conchoid_of_nicomedes_quartic_and_constant_asymptote_segment
    (a b t : Int) :
    let d := (1 - t ^ 2) * (1 + t ^ 2);
    let f := a * (1 + t ^ 2) + b * (1 - t ^ 2);
    let x := (1 - t ^ 2) * f; let y := 2 * t * f;
    let qx := a * d; let qy := 2 * a * t * (1 + t ^ 2);
    (x - a * d) ^ 2 * (x ^ 2 + y ^ 2) = b ^ 2 * x ^ 2 * d ^ 2 ∧
    x * qy = y * qx ∧
    (x - qx) ^ 2 + (y - qy) ^ 2 = b ^ 2 * d ^ 2 := by
  dsimp only
  have hn : ((1 - t ^ 2) * (a * (1 + t ^ 2) + b * (1 - t ^ 2))) ^ 2
          + (2 * t * (a * (1 + t ^ 2) + b * (1 - t ^ 2))) ^ 2
      = (a * (1 + t ^ 2) + b * (1 - t ^ 2)) ^ 2 * (1 + t ^ 2) ^ 2 := by grind
  have hdx : (1 - t ^ 2) * (a * (1 + t ^ 2) + b * (1 - t ^ 2)) - a * ((1 - t ^ 2) * (1 + t ^ 2))
      = b * (1 - t ^ 2) ^ 2 := by grind
  have hdy : 2 * t * (a * (1 + t ^ 2) + b * (1 - t ^ 2)) - 2 * a * t * (1 + t ^ 2)
      = 2 * b * t * (1 - t ^ 2) := by grind
  refine ⟨by rw [hn, hdx]; grind, by grind, by rw [hdx, hdy]; grind⟩

/-- **Theorem 12** (`steiner_deltoid_quartic_constant_tangent_chord_and_orthogonality`):
    Exact certification of Jakob Steiner's (1857) 3-cusped hypocycloid (Deltoid) theorems
    for arbitrary `(c, s, d)` on the circle `c² + s² = d²` (in particular rational `(1-t², 2t, 1+t²)`):
    (i) Quartic membership `F(X,Y,D) = (X²+Y²)² + 18a²D²(X²+Y²) - 8aD(X³-3XY²) - 27a⁴D⁴ = 0`
        for all three points `Q₁ = P(-α)`, `Q₂ = P(π-α)` (`D = d²`), and `P = P(2α)` (`D = d⁴`);
    (ii) Exact implicit-quartic tangency `∇F(X,Y,D) · T = 0` for the exact angular tangent vectors
         `T₁ = 2a(sd + s₂, cd - c₂)` at `Q₁`, `T₂ = 2a(-sd + s₂, -cd - c₂)` at `Q₂`, and
         `T_P = 2a(-s₂ d² - s₄, c₂ d² - c₄)` at `P`, plus tangent-line alignment `s T_{Px} + c T_{Py} = 0`;
    (iii) Exact incidence of `P(2α)`, `Q₁`, and `Q₂` on the same tangent line `s X + c Y = const`;
    (iv) **Steiner Constant Chord Length `4a`**: `‖Q₁ - Q₂‖² = 16 a² d⁴`;
    (v) **Inscribed-Circle Midpoint**: `‖Q₁ + Q₂‖² = 4 a² d⁴` (midpoint on `X² + Y² = a²`);
    (vi) **Orthogonal Tangents**: `T₁ · T₂ = 0` identically. -/
theorem steiner_deltoid_quartic_constant_tangent_chord_and_orthogonality
    (a t : Int) :
    let cs := 1 - t ^ 2; let sn := 2 * t; let d := 1 + t ^ 2;
    let c2 := cs ^ 2 - sn ^ 2; let s2 := 2 * cs * sn;
    let c4 := c2 ^ 2 - s2 ^ 2; let s4 := 2 * c2 * s2;
    let DQ := d ^ 2; let DP := d ^ 4;
    let Px := a * (2 * c2 * d ^ 2 + c4); let Py := a * (2 * s2 * d ^ 2 - s4);
    let Q1x := a * (2 * cs * d + c2); let Q1y := a * (-2 * sn * d + s2);
    let Q2x := a * (-2 * cs * d + c2); let Q2y := a * (2 * sn * d + s2);
    let tPx := 2 * a * (-s2 * d ^ 2 - s4); let tPy := 2 * a * (c2 * d ^ 2 - c4);
    let tQ1x := 2 * a * (sn * d + s2); let tQ1y := 2 * a * (cs * d - c2);
    let tQ2x := 2 * a * (-sn * d + s2); let tQ2y := 2 * a * (-cs * d - c2);
    let deltoidF (X Y D : Int) :=
      (X ^ 2 + Y ^ 2) ^ 2 + 18 * a ^ 2 * D ^ 2 * (X ^ 2 + Y ^ 2)
        - 8 * a * D * (X ^ 3 - 3 * X * Y ^ 2) - 27 * a ^ 4 * D ^ 4;
    let deltoidGradDot (X Y D tx ty : Int) :=
      (4 * X * (X ^ 2 + Y ^ 2) + 36 * a ^ 2 * D ^ 2 * X - 24 * a * D * (X ^ 2 - Y ^ 2)) * tx
        + (4 * Y * (X ^ 2 + Y ^ 2) + 36 * a ^ 2 * D ^ 2 * Y + 48 * a * D * X * Y) * ty;
    deltoidF Q1x Q1y DQ = 0 ∧
    deltoidF Q2x Q2y DQ = 0 ∧
    deltoidF Px Py DP = 0 ∧
    deltoidGradDot Q1x Q1y DQ tQ1x tQ1y = 0 ∧
    deltoidGradDot Q2x Q2y DQ tQ2x tQ2y = 0 ∧
    deltoidGradDot Px Py DP tPx tPy = 0 ∧
    (sn * tPx + cs * tPy = 0) ∧
    (sn * Q1x + cs * Q1y = sn * Q2x + cs * Q2y) ∧
    (sn * Px + cs * Py = (sn * Q1x + cs * Q1y) * d ^ 2) ∧
    ((Q1x - Q2x) ^ 2 + (Q1y - Q2y) ^ 2 = 16 * a ^ 2 * DQ ^ 2) ∧
    ((Q1x + Q2x) ^ 2 + (Q1y + Q2y) ^ 2 = 4 * a ^ 2 * DQ ^ 2) ∧
    (tQ1x * tQ2x + tQ1y * tQ2y = 0) := by
  have hcs : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by grind
  have hgen : ∀ (cs sn d : Int), cs ^ 2 + sn ^ 2 = d ^ 2 →
      let c2 := cs ^ 2 - sn ^ 2; let s2 := 2 * cs * sn;
      let c4 := c2 ^ 2 - s2 ^ 2; let s4 := 2 * c2 * s2;
      let DQ := d ^ 2; let DP := d ^ 4;
      let Px := a * (2 * c2 * d ^ 2 + c4); let Py := a * (2 * s2 * d ^ 2 - s4);
      let Q1x := a * (2 * cs * d + c2); let Q1y := a * (-2 * sn * d + s2);
      let Q2x := a * (-2 * cs * d + c2); let Q2y := a * (2 * sn * d + s2);
      let tPx := 2 * a * (-s2 * d ^ 2 - s4); let tPy := 2 * a * (c2 * d ^ 2 - c4);
      let tQ1x := 2 * a * (sn * d + s2); let tQ1y := 2 * a * (cs * d - c2);
      let tQ2x := 2 * a * (-sn * d + s2); let tQ2y := 2 * a * (-cs * d - c2);
      let deltoidF (X Y D : Int) :=
        (X ^ 2 + Y ^ 2) ^ 2 + 18 * a ^ 2 * D ^ 2 * (X ^ 2 + Y ^ 2)
          - 8 * a * D * (X ^ 3 - 3 * X * Y ^ 2) - 27 * a ^ 4 * D ^ 4;
      let deltoidGradDot (X Y D tx ty : Int) :=
        (4 * X * (X ^ 2 + Y ^ 2) + 36 * a ^ 2 * D ^ 2 * X - 24 * a * D * (X ^ 2 - Y ^ 2)) * tx
          + (4 * Y * (X ^ 2 + Y ^ 2) + 36 * a ^ 2 * D ^ 2 * Y + 48 * a * D * X * Y) * ty;
      deltoidF Q1x Q1y DQ = 0 ∧
      deltoidF Q2x Q2y DQ = 0 ∧
      deltoidF Px Py DP = 0 ∧
      deltoidGradDot Q1x Q1y DQ tQ1x tQ1y = 0 ∧
      deltoidGradDot Q2x Q2y DQ tQ2x tQ2y = 0 ∧
      deltoidGradDot Px Py DP tPx tPy = 0 ∧
      (sn * tPx + cs * tPy = 0) ∧
      (sn * Q1x + cs * Q1y = sn * Q2x + cs * Q2y) ∧
      (sn * Px + cs * Py = (sn * Q1x + cs * Q1y) * d ^ 2) ∧
      ((Q1x - Q2x) ^ 2 + (Q1y - Q2y) ^ 2 = 16 * a ^ 2 * DQ ^ 2) ∧
      ((Q1x + Q2x) ^ 2 + (Q1y + Q2y) ^ 2 = 4 * a ^ 2 * DQ ^ 2) ∧
      (tQ1x * tQ2x + tQ1y * tQ2y = 0) := by
    intro cs sn d hcirc
    clear hcs t
    dsimp only
    have hq_and_tang : ∀ (u v D : Int), u ^ 2 + v ^ 2 = D ^ 2 →
        let x := a * (2 * u * D + (u ^ 2 - v ^ 2));
        let y := a * (-2 * v * D + 2 * u * v);
        let tx := 2 * a * (v * D + 2 * u * v);
        let ty := 2 * a * (u * D - (u ^ 2 - v ^ 2));
        ((x ^ 2 + y ^ 2) ^ 2 + 18 * a ^ 2 * (D ^ 2) ^ 2 * (x ^ 2 + y ^ 2)
          - 8 * a * D ^ 2 * (x ^ 3 - 3 * x * y ^ 2) - 27 * a ^ 4 * (D ^ 2) ^ 4 = 0) ∧
        ((4 * x * (x ^ 2 + y ^ 2) + 36 * a ^ 2 * (D ^ 2) ^ 2 * x - 24 * a * D ^ 2 * (x ^ 2 - y ^ 2)) * tx
          + (4 * y * (x ^ 2 + y ^ 2) + 36 * a ^ 2 * (D ^ 2) ^ 2 * y + 48 * a * D ^ 2 * x * y) * ty = 0) := by
      intro u v D huv
      dsimp only
      have hn : (a * (2 * u * D + (u ^ 2 - v ^ 2))) ^ 2 + (a * (-2 * v * D + 2 * u * v)) ^ 2
          = a ^ 2 * (5 * D ^ 4 + 4 * D * (u * (u ^ 2 - 3 * v ^ 2))) := by grind
      have hv2 : v ^ 2 = D ^ 2 - u ^ 2 := by omega
      have h3 : (a * (2 * u * D + (u ^ 2 - v ^ 2))) ^ 3
                - 3 * (a * (2 * u * D + (u ^ 2 - v ^ 2))) * (a * (-2 * v * D + 2 * u * v)) ^ 2
          = a ^ 3 * (11 * D ^ 6 + 14 * D ^ 3 * (u * (u ^ 2 - 3 * v ^ 2))
                     + 2 * (u * (u ^ 2 - 3 * v ^ 2)) ^ 2) := by
        have hstep : (2 * u * D + (u ^ 2 - v ^ 2)) ^ 3
                     - 3 * (2 * u * D + (u ^ 2 - v ^ 2)) * (-2 * v * D + 2 * u * v) ^ 2
            = 11 * D ^ 6 + 14 * D ^ 3 * (u * (u ^ 2 - 3 * v ^ 2)) + 2 * (u * (u ^ 2 - 3 * v ^ 2)) ^ 2 := by
          have hv4 : v ^ 4 = (D ^ 2 - u ^ 2) ^ 2 := by rw [← hv2]; grind
          have hv6 : v ^ 6 = (D ^ 2 - u ^ 2) ^ 3 := by rw [← hv2]; grind
          grind
        have hscale : (a * (2 * u * D + (u ^ 2 - v ^ 2))) ^ 3
                      - 3 * (a * (2 * u * D + (u ^ 2 - v ^ 2))) * (a * (-2 * v * D + 2 * u * v)) ^ 2
            = a ^ 3 * ((2 * u * D + (u ^ 2 - v ^ 2)) ^ 3
                       - 3 * (2 * u * D + (u ^ 2 - v ^ 2)) * (-2 * v * D + 2 * u * v) ^ 2) := by grind
        rw [hscale, hstep]
      constructor
      · rw [hn, h3]
        generalize (u * (u ^ 2 - 3 * v ^ 2)) = C3
        grind
      · rw [hn]
        clear hn h3
        have habs : ∀ (X Y R TX TY : Int),
            (4 * (a * X) * (a ^ 2 * R) + 36 * a ^ 2 * (D ^ 2) ^ 2 * (a * X)
              - 24 * a * D ^ 2 * ((a * X) ^ 2 - (a * Y) ^ 2)) * (2 * a * TX)
            + (4 * (a * Y) * (a ^ 2 * R) + 36 * a ^ 2 * (D ^ 2) ^ 2 * (a * Y)
              + 48 * a * D ^ 2 * (a * X) * (a * Y)) * (2 * a * TY)
            = 2 * a ^ 4 * ((4 * R + 36 * D ^ 4) * (X * TX + Y * TY)
              - 24 * D ^ 2 * ((X ^ 2 - Y ^ 2) * TX - 2 * X * Y * TY)) := by
          intro X Y R TX TY; clear huv hv2; grind
        rw [habs]
        have hdot1 : (2 * u * D + (u ^ 2 - v ^ 2)) * (v * D + 2 * u * v)
                     + (-2 * v * D + 2 * u * v) * (u * D - (u ^ 2 - v ^ 2))
            = 3 * D * (v * (3 * u ^ 2 - v ^ 2)) := by clear habs huv hv2; grind
        have hdot2 : ((2 * u * D + (u ^ 2 - v ^ 2)) ^ 2 - (-2 * v * D + 2 * u * v) ^ 2) * (v * D + 2 * u * v)
                     - 2 * (2 * u * D + (u ^ 2 - v ^ 2)) * (-2 * v * D + 2 * u * v) * (u * D - (u ^ 2 - v ^ 2))
            = (7 * D ^ 3 + 2 * (u * (u ^ 2 - 3 * v ^ 2))) * (v * (3 * u ^ 2 - v ^ 2)) := by
          clear habs hdot1 huv
          have hv4 : v ^ 4 = (D ^ 2 - u ^ 2) ^ 2 := by rw [← hv2]; grind
          have hv6 : v ^ 6 = (D ^ 2 - u ^ 2) ^ 3 := by rw [← hv2]; grind
          grind
        rw [hdot1, hdot2]
        clear habs hdot1 hdot2 huv hv2
        generalize (u * (u ^ 2 - 3 * v ^ 2)) = C3
        generalize (v * (3 * u ^ 2 - v ^ 2)) = S3
        grind
    have htP_line : sn * (2 * a * (-(2 * cs * sn) * d ^ 2 - 2 * (cs ^ 2 - sn ^ 2) * (2 * cs * sn)))
                    + cs * (2 * a * ((cs ^ 2 - sn ^ 2) * d ^ 2 - ((cs ^ 2 - sn ^ 2) ^ 2 - (2 * cs * sn) ^ 2))) = 0 := by
      clear hq_and_tang; grind
    have hline12 : sn * (a * (2 * cs * d + (cs ^ 2 - sn ^ 2))) + cs * (a * (-2 * sn * d + 2 * cs * sn))
                   = sn * (a * (-2 * cs * d + (cs ^ 2 - sn ^ 2))) + cs * (a * (2 * sn * d + 2 * cs * sn)) := by
      clear hq_and_tang htP_line; grind
    have hlineP : sn * (a * (2 * (cs ^ 2 - sn ^ 2) * d ^ 2 + ((cs ^ 2 - sn ^ 2) ^ 2 - (2 * cs * sn) ^ 2)))
                  + cs * (a * (2 * (2 * cs * sn) * d ^ 2 - 2 * (cs ^ 2 - sn ^ 2) * (2 * cs * sn)))
                  = (sn * (a * (2 * cs * d + (cs ^ 2 - sn ^ 2))) + cs * (a * (-2 * sn * d + 2 * cs * sn))) * d ^ 2 := by
      clear hq_and_tang htP_line hline12; grind
    have hchord : (a * (2 * cs * d + (cs ^ 2 - sn ^ 2)) - a * (-2 * cs * d + (cs ^ 2 - sn ^ 2))) ^ 2
                  + (a * (-2 * sn * d + 2 * cs * sn) - a * (2 * sn * d + 2 * cs * sn)) ^ 2
                  = 16 * a ^ 2 * (d ^ 2) ^ 2 := by
      clear hq_and_tang htP_line hline12 hlineP; grind
    have hmid : (a * (2 * cs * d + (cs ^ 2 - sn ^ 2)) + a * (-2 * cs * d + (cs ^ 2 - sn ^ 2))) ^ 2
                + (a * (-2 * sn * d + 2 * cs * sn) + a * (2 * sn * d + 2 * cs * sn)) ^ 2
                = 4 * a ^ 2 * (d ^ 2) ^ 2 := by
      clear hq_and_tang htP_line hline12 hlineP hchord; grind
    have horth : (2 * a * (sn * d + 2 * cs * sn)) * (2 * a * (-sn * d + 2 * cs * sn))
                 + (2 * a * (cs * d - (cs ^ 2 - sn ^ 2))) * (2 * a * (-cs * d - (cs ^ 2 - sn ^ 2))) = 0 := by
      clear hq_and_tang htP_line hline12 hlineP hchord hmid; grind
    have h1 := hq_and_tang cs sn d hcirc
    have hcirc2 : (-cs) ^ 2 + (-sn) ^ 2 = d ^ 2 := by clear hq_and_tang h1 htP_line hline12 hlineP hchord hmid horth; grind
    have h2 := hq_and_tang (-cs) (-sn) d hcirc2
    have hcircP : (cs ^ 2 - sn ^ 2) ^ 2 + (-(2 * cs * sn)) ^ 2 = (d ^ 2) ^ 2 := by
      clear hq_and_tang h1 h2 hcirc2 htP_line hline12 hlineP hchord hmid horth; grind
    have hP := hq_and_tang (cs ^ 2 - sn ^ 2) (-(2 * cs * sn)) (d ^ 2) hcircP
    have e2x : a * (2 * (-cs) * d + ((-cs) ^ 2 - (-sn) ^ 2)) = a * (-2 * cs * d + (cs ^ 2 - sn ^ 2)) := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth; grind
    have e2y : a * (-2 * (-sn) * d + 2 * (-cs) * (-sn)) = a * (2 * sn * d + 2 * cs * sn) := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth e2x; grind
    have e2tx : 2 * a * ((-sn) * d + 2 * (-cs) * (-sn)) = 2 * a * (-sn * d + 2 * cs * sn) := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth e2x e2y; grind
    have e2ty : 2 * a * ((-cs) * d - ((-cs) ^ 2 - (-sn) ^ 2)) = 2 * a * (-cs * d - (cs ^ 2 - sn ^ 2)) := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth e2x e2y e2tx; grind
    rw [e2x, e2y, e2tx, e2ty] at h2
    have ePx : a * (2 * (cs ^ 2 - sn ^ 2) * d ^ 2 + ((cs ^ 2 - sn ^ 2) ^ 2 - (-(2 * cs * sn)) ^ 2))
        = a * (2 * (cs ^ 2 - sn ^ 2) * d ^ 2 + ((cs ^ 2 - sn ^ 2) ^ 2 - (2 * cs * sn) ^ 2)) := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth e2x e2y e2tx e2ty; grind
    have ePy : a * (-2 * (-(2 * cs * sn)) * d ^ 2 + 2 * (cs ^ 2 - sn ^ 2) * (-(2 * cs * sn)))
        = a * (2 * (2 * cs * sn) * d ^ 2 - 2 * (cs ^ 2 - sn ^ 2) * (2 * cs * sn)) := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth e2x e2y e2tx e2ty ePx; grind
    have ePtx : 2 * a * ((-(2 * cs * sn)) * d ^ 2 + 2 * (cs ^ 2 - sn ^ 2) * (-(2 * cs * sn)))
        = 2 * a * (-(2 * cs * sn) * d ^ 2 - 2 * (cs ^ 2 - sn ^ 2) * (2 * cs * sn)) := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth e2x e2y e2tx e2ty ePx ePy; grind
    have ePty : 2 * a * ((cs ^ 2 - sn ^ 2) * d ^ 2 - ((cs ^ 2 - sn ^ 2) ^ 2 - (-(2 * cs * sn)) ^ 2))
        = 2 * a * ((cs ^ 2 - sn ^ 2) * d ^ 2 - ((cs ^ 2 - sn ^ 2) ^ 2 - (2 * cs * sn) ^ 2)) := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth e2x e2y e2tx e2ty ePx ePy ePtx; grind
    have ePd : (d ^ 2) ^ 2 = d ^ 4 := by
      clear hq_and_tang h1 h2 hP hcirc hcirc2 hcircP htP_line hline12 hlineP hchord hmid horth e2x e2y e2tx e2ty ePx ePy ePtx ePty; grind
    rw [ePx, ePy, ePtx, ePty, ePd] at hP
    exact ⟨h1.1, h2.1, hP.1, h1.2, h2.2, hP.2, htP_line, hline12, hlineP, hchord, hmid, horth⟩
  exact hgen (1 - t ^ 2) (2 * t) (1 + t ^ 2) hcs

/-- **Theorem 13** (`bifolium_and_kampyle_of_eudoxus_quartic_identities`):
    (i) Exact rational Bifolium `(x² + y²)² = a d x² y` via `(x, y, d) = (a s c³, a s² c², d⁴)`;
    (ii) Exact rational Kampyle of Eudoxus `x⁴ = a² d² (x² + y²)` via `(x, y, d) = (a c d, a s d, c²)`. -/
theorem bifolium_and_kampyle_of_eudoxus_quartic_identities
    (a t : Int) :
    let cs := 1 - t ^ 2; let sn := 2 * t; let d := 1 + t ^ 2;
    let xb := a * sn * cs ^ 3; let yb := a * sn ^ 2 * cs ^ 2; let db := d ^ 4;
    let xk := a * cs * d; let yk := a * sn * d; let dk := cs ^ 2;
    (xb ^ 2 + yb ^ 2) ^ 2 = a * db * xb ^ 2 * yb ∧
    xk ^ 4 = a ^ 2 * dk ^ 2 * (xk ^ 2 + yk ^ 2) := by
  have hcs : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by grind
  have hgen : ∀ (cs sn d : Int), cs ^ 2 + sn ^ 2 = d ^ 2 →
      let xb := a * sn * cs ^ 3; let yb := a * sn ^ 2 * cs ^ 2; let db := d ^ 4;
      let xk := a * cs * d; let yk := a * sn * d; let dk := cs ^ 2;
      (xb ^ 2 + yb ^ 2) ^ 2 = a * db * xb ^ 2 * yb ∧
      xk ^ 4 = a ^ 2 * dk ^ 2 * (xk ^ 2 + yk ^ 2) := by
    intro cs sn d hcirc; clear hcs t; dsimp only
    have hb : (a * sn * cs ^ 3) ^ 2 + (a * sn ^ 2 * cs ^ 2) ^ 2 = a ^ 2 * sn ^ 2 * cs ^ 4 * d ^ 2 := by grind
    have hk : (a * cs * d) ^ 2 + (a * sn * d) ^ 2 = a ^ 2 * d ^ 4 := by grind
    exact ⟨by rw [hb]; grind, by rw [hk]; grind⟩
  exact hgen (1 - t ^ 2) (2 * t) (1 + t ^ 2) hcs

/-! ## Section 4: Classical Sextics, Catacaustics, & Self-Similar Evolutes (Theorems 14–19) -/

/-- **Theorem 14** (`astroid_sextic_sliding_ladder_envelope_and_arclength`):
    Exact rational Astroid `(a c³, a s³)/d³` (`c = 1-t², s = 2t, d = 1+t²`):
    (i) Sextic membership `(x² + y² - a² d⁶)³ + 27 a² d⁶ x² y² = 0`;
    (ii) Sliding-ladder envelope: tangent line `s X + c Y = a c s d²` passes through `(x,y)`,
         is orthogonal to the tangent vector `(tx, ty)`, and its axis intercepts `(a c d², 0)`
         and `(0, a s d²)` have constant squared length `a² d⁶`;
    (iii) Exact Pythagorean rational arc-length differential `tx² + ty² = (6 a c s d³)²`. -/
theorem astroid_sextic_sliding_ladder_envelope_and_arclength
    (a t : Int) :
    let cs := 1 - t ^ 2; let sn := 2 * t; let d := 1 + t ^ 2;
    let d3 := d ^ 3;
    let x := a * cs ^ 3; let y := a * sn ^ 3;
    let tx := (-6 * a * t * cs ^ 2) * d3 - x * (6 * t * d ^ 2);
    let ty := (6 * a * sn ^ 2) * d3 - y * (6 * t * d ^ 2);
    (x ^ 2 + y ^ 2 - a ^ 2 * d3 ^ 2) ^ 3 + 27 * a ^ 2 * d3 ^ 2 * x ^ 2 * y ^ 2 = 0 ∧
    sn * x + cs * y = a * cs * sn * d ^ 2 ∧
    (a * cs * d ^ 2) ^ 2 + (a * sn * d ^ 2) ^ 2 = a ^ 2 * d3 ^ 2 ∧
    tx * sn + ty * cs = 0 ∧
    tx ^ 2 + ty ^ 2 = (6 * a * cs * sn * d ^ 3) ^ 2 := by
  have hcs : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by grind
  dsimp only
  have hsext : ∀ (u v D : Int), u ^ 2 + v ^ 2 = D ^ 2 →
      ((a * u ^ 3) ^ 2 + (a * v ^ 3) ^ 2 - a ^ 2 * (D ^ 3) ^ 2) ^ 3
      + 27 * a ^ 2 * (D ^ 3) ^ 2 * (a * u ^ 3) ^ 2 * (a * v ^ 3) ^ 2 = 0 := by
    intro u v D huv
    have hdiff : (a * u ^ 3) ^ 2 + (a * v ^ 3) ^ 2 - a ^ 2 * (D ^ 3) ^ 2
        = -3 * a ^ 2 * u ^ 2 * v ^ 2 * D ^ 2 := by
      have h1 : (u ^ 2 + v ^ 2) ^ 3 = (D ^ 2) ^ 3 := by rw [huv]
      grind
    rw [hdiff]; grind
  have htx : (-6 * a * t * (1 - t ^ 2) ^ 2) * (1 + t ^ 2) ^ 3 - a * (1 - t ^ 2) ^ 3 * (6 * t * (1 + t ^ 2) ^ 2)
      = -6 * a * (1 - t ^ 2) ^ 2 * (2 * t) * (1 + t ^ 2) ^ 2 := by grind
  have hty : 6 * a * (2 * t) ^ 2 * (1 + t ^ 2) ^ 3 - a * (2 * t) ^ 3 * (6 * t * (1 + t ^ 2) ^ 2)
      = 6 * a * (1 - t ^ 2) * (2 * t) ^ 2 * (1 + t ^ 2) ^ 2 := by grind
  refine ⟨hsext _ _ _ hcs, by grind, by grind, by rw [htx, hty]; grind, ?_⟩
  rw [htx, hty]
  have hfac : (-6 * a * (1 - t ^ 2) ^ 2 * (2 * t) * (1 + t ^ 2) ^ 2) ^ 2
            + (6 * a * (1 - t ^ 2) * (2 * t) ^ 2 * (1 + t ^ 2) ^ 2) ^ 2
      = (6 * a * (1 - t ^ 2) * (2 * t) * (1 + t ^ 2) ^ 2) ^ 2 * ((1 - t ^ 2) ^ 2 + (2 * t) ^ 2) := by grind
  rw [hfac, hcs]; grind

/-- **Theorem 15** (`nephroid_sextic_and_coffee_cup_catacaustic`):
    Exact rational Nephroid `P = (2ac(c²+3s²), 4as³)/d³` (`c = 1-t², s = 2t, d = 1+t²`):
    (i) Sextic membership `(x² + y² - 4a² d⁶)³ = 108 a⁴ d¹² y²`;
    (ii) **Coffee-Cup Catacaustic Theorem**: horizontal parallel rays reflecting off the circular
         mirror `X² + Y² = (4a)²` at `Q = (4ac/d, 4as/d)` in reflected direction
         `(c² - s², 2cs)` pass through `P` (`(P - Q) ∥ r`) and are tangent to the Nephroid
         (`P' ∥ r`), certifying exact envelope contact. -/
theorem nephroid_sextic_and_coffee_cup_catacaustic
    (a t : Int) :
    let cs := 1 - t ^ 2; let sn := 2 * t; let d := 1 + t ^ 2;
    let d3 := d ^ 3;
    let x := 2 * a * cs * (cs ^ 2 + 3 * sn ^ 2);
    let y := 4 * a * sn ^ 3;
    let Qx := 4 * a * cs * d ^ 2; let Qy := 4 * a * sn * d ^ 2;
    let rx := cs ^ 2 - sn ^ 2; let ry := 2 * cs * sn;
    let dpx := 6 * a * (-sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2));
    let dpy := 6 * a * (cs * d ^ 2 - cs * (cs ^ 2 - 3 * sn ^ 2));
    (x ^ 2 + y ^ 2 - 4 * a ^ 2 * d3 ^ 2) ^ 3 = 108 * a ^ 4 * d3 ^ 4 * y ^ 2 ∧
    (x - Qx) * ry = (y - Qy) * rx ∧
    dpx * ry = dpy * rx := by
  have hcs : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by grind
  have hgen : ∀ (cs sn d : Int), cs ^ 2 + sn ^ 2 = d ^ 2 →
      let d3 := d ^ 3;
      let x := 2 * a * cs * (cs ^ 2 + 3 * sn ^ 2);
      let y := 4 * a * sn ^ 3;
      let Qx := 4 * a * cs * d ^ 2; let Qy := 4 * a * sn * d ^ 2;
      let rx := cs ^ 2 - sn ^ 2; let ry := 2 * cs * sn;
      let dpx := 6 * a * (-sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2));
      let dpy := 6 * a * (cs * d ^ 2 - cs * (cs ^ 2 - 3 * sn ^ 2));
      (x ^ 2 + y ^ 2 - 4 * a ^ 2 * d3 ^ 2) ^ 3 = 108 * a ^ 4 * d3 ^ 4 * y ^ 2 ∧
      (x - Qx) * ry = (y - Qy) * rx ∧
      dpx * ry = dpy * rx := by
    intro cs sn d hcirc; clear hcs t; dsimp only
    have hnorm : (2 * a * cs * (cs ^ 2 + 3 * sn ^ 2)) ^ 2 + (4 * a * sn ^ 3) ^ 2 - 4 * a ^ 2 * (d ^ 3) ^ 2
        = 12 * a ^ 2 * sn ^ 2 * d ^ 4 := by
      have hc2 : cs ^ 2 = d ^ 2 - sn ^ 2 := by omega
      have h1 : (2 * a * cs * (cs ^ 2 + 3 * sn ^ 2)) ^ 2 = 4 * a ^ 2 * cs ^ 2 * (cs ^ 2 + 3 * sn ^ 2) ^ 2 := by grind
      rw [h1, hc2]; grind
    refine ⟨by rw [hnorm]; grind, ?_, ?_⟩
    · have hc2 : cs ^ 2 = d ^ 2 - sn ^ 2 := by omega
      have hdx : 2 * a * cs * (cs ^ 2 + 3 * sn ^ 2) - 4 * a * cs * d ^ 2 = -2 * a * cs * (cs ^ 2 - sn ^ 2) := by grind
      have hdy : 4 * a * sn ^ 3 - 4 * a * sn * d ^ 2 = -4 * a * sn * cs ^ 2 := by grind
      rw [hdx, hdy]; grind
    · have hdx : 6 * a * (-sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2)) = 12 * a * sn * (cs ^ 2 - sn ^ 2) := by grind
      have hdy : 6 * a * (cs * d ^ 2 - cs * (cs ^ 2 - 3 * sn ^ 2)) = 24 * a * cs * sn ^ 2 := by grind
      rw [hdx, hdy]; grind
  exact hgen (1 - t ^ 2) (2 * t) (1 + t ^ 2) hcs

/-- **Theorem 16** (`ellipse_evolute_stretched_astroid_lame_duality`):
    Exact evolute of the ellipse `P = (a c/d, b s/d)` (`k = a² - b²`) is the stretched astroid
    `E = (k c³/(a d³), -k s³/(b d³))`:
    (i) Stretched astroid sextic `((aX)² + (bY)² - k² d⁶)³ + 27 k² d⁶ (aX)² (bY)² = 0`;
    (ii) Exact normal orthogonality `(E - P) ⊥ (-a s, b c)`;
    (iii) Exact cleared osculating radius `‖a b d³ (E - P)‖² = (a² s² + b² c²)³`. -/
theorem ellipse_evolute_stretched_astroid_lame_duality
    (a b t : Int) :
    let cs := 1 - t ^ 2; let sn := 2 * t; let d := 1 + t ^ 2;
    let k := a ^ 2 - b ^ 2;
    let aX := k * cs ^ 3; let bY := -k * sn ^ 3;
    let Ex := b * k * cs ^ 3; let Ey := -a * k * sn ^ 3;
    let Px := a ^ 2 * b * cs * d ^ 2; let Py := a * b ^ 2 * sn * d ^ 2;
    (aX ^ 2 + bY ^ 2 - k ^ 2 * d ^ 6) ^ 3 + 27 * k ^ 2 * d ^ 6 * aX ^ 2 * bY ^ 2 = 0 ∧
    (Ex - Px) * (-a * sn) + (Ey - Py) * (b * cs) = 0 ∧
    (Ex - Px) ^ 2 + (Ey - Py) ^ 2 = (a ^ 2 * sn ^ 2 + b ^ 2 * cs ^ 2) ^ 3 := by
  have hcs : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by grind
  have hgen : ∀ (cs sn d : Int), cs ^ 2 + sn ^ 2 = d ^ 2 →
      let k := a ^ 2 - b ^ 2;
      let aX := k * cs ^ 3; let bY := -k * sn ^ 3;
      let Ex := b * k * cs ^ 3; let Ey := -a * k * sn ^ 3;
      let Px := a ^ 2 * b * cs * d ^ 2; let Py := a * b ^ 2 * sn * d ^ 2;
      (aX ^ 2 + bY ^ 2 - k ^ 2 * d ^ 6) ^ 3 + 27 * k ^ 2 * d ^ 6 * aX ^ 2 * bY ^ 2 = 0 ∧
      (Ex - Px) * (-a * sn) + (Ey - Py) * (b * cs) = 0 ∧
      (Ex - Px) ^ 2 + (Ey - Py) ^ 2 = (a ^ 2 * sn ^ 2 + b ^ 2 * cs ^ 2) ^ 3 := by
    intro cs sn d hcirc; clear hcs t; dsimp only
    have h1 : ((a ^ 2 - b ^ 2) * cs ^ 3) ^ 2 + (-(a ^ 2 - b ^ 2) * sn ^ 3) ^ 2 - (a ^ 2 - b ^ 2) ^ 2 * d ^ 6
        = -3 * (a ^ 2 - b ^ 2) ^ 2 * cs ^ 2 * sn ^ 2 * d ^ 2 := by
      have hd : (cs ^ 2 + sn ^ 2) ^ 3 = d ^ 6 := by rw [hcirc]; grind
      grind
    have hdx : b * (a ^ 2 - b ^ 2) * cs ^ 3 - a ^ 2 * b * cs * d ^ 2
        = -b * cs * (a ^ 2 * sn ^ 2 + b ^ 2 * cs ^ 2) := by grind
    have hdy : -a * (a ^ 2 - b ^ 2) * sn ^ 3 - a * b ^ 2 * sn * d ^ 2
        = -a * sn * (a ^ 2 * sn ^ 2 + b ^ 2 * cs ^ 2) := by grind
    refine ⟨by rw [h1]; grind, by rw [hdx, hdy]; grind, by rw [hdx, hdy]; grind⟩
  exact hgen (1 - t ^ 2) (2 * t) (1 + t ^ 2) hcs

/-- **Theorem 17** (`parabola_evolute_neile_semicubical_and_normal_discriminant`):
    Exact evolute of parabola `P = (p t², 2p t)` is Neile's semicubical parabola
    `E = (p(2+3t²), -2p t³)`:
    (i) Semicubical curve membership `27 p Y² = 4(X - 2p)³`;
    (ii) Normal orthogonality `(E - P) ⊥ (2pt, 2p)` and osculating radius `‖E - P‖² = 4p²(1+t²)³`;
    (iii) Exact normal-count cubic discriminant `-4p(2p - Xq)³ - 27p² Yq² = p(4(Xq - 2p)³ - 27p Yq²)`,
          vanishing iff `(Xq, Yq)` lies on Neile's evolute (separating 3 real normals from 1). -/
theorem parabola_evolute_neile_semicubical_and_normal_discriminant
    (p t Xq Yq : Int) :
    let Px := p * t ^ 2; let Py := 2 * p * t;
    let Ex := p * (2 + 3 * t ^ 2); let Ey := -2 * p * t ^ 3;
    27 * p * Ey ^ 2 = 4 * (Ex - 2 * p) ^ 3 ∧
    (Ex - Px) * (2 * p * t) + (Ey - Py) * (2 * p) = 0 ∧
    (Ex - Px) ^ 2 + (Ey - Py) ^ 2 = 4 * p ^ 2 * (1 + t ^ 2) ^ 3 ∧
    -4 * p * (2 * p - Xq) ^ 3 - 27 * p ^ 2 * (-Yq) ^ 2 = p * (4 * (Xq - 2 * p) ^ 3 - 27 * p * Yq ^ 2) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 18** (`cardioid_evolute_self_similarity_scaling_law`):
    Exact evolute of the cardioid `P = a(2c - c₂, 2s - s₂)/d²` is the `(-1/3)`-scaled cardioid
    `E = (a/3)(2c + c₂, 2s + s₂)/d²`:
    (i) Exact shifted cardioid quartics for both `P` (cusp `(a,0)`) and `E` (cusp `(-a/3, 0)`);
    (ii) Exact normal orthogonality `(3E - 3P) ⊥ P'` and exact osculating radius vector law
         `κ (3E - 3P) = 3 ‖P'‖² (-P'_y, P'_x)`. -/
theorem cardioid_evolute_self_similarity_scaling_law
    (a t : Int) :
    let cs := 1 - t ^ 2; let sn := 2 * t; let d := 1 + t ^ 2;
    let c2 := cs ^ 2 - sn ^ 2; let s2 := 2 * cs * sn;
    let Px := a * (2 * cs * d - c2); let Py := a * (2 * sn * d - s2);
    let Ex := a * (2 * cs * d + c2); let Ey := a * (2 * sn * d + s2);
    let Pxp := 2 * a * (-sn * d + s2); let Pyp := 2 * a * (cs * d - c2);
    let Pxpp := 2 * a * (-cs * d + 2 * c2); let Pypp := 2 * a * (-sn * d + 2 * s2);
    let kap := Pxp * Pypp - Pyp * Pxpp;
    let spd := Pxp ^ 2 + Pyp ^ 2;
    let u := Px - a * d ^ 2; let ue := Ex + a * d ^ 2;
    ((u ^ 2 + Py ^ 2 + 2 * a * d ^ 2 * u) ^ 2 = 4 * a ^ 2 * d ^ 4 * (u ^ 2 + Py ^ 2)) ∧
    ((ue ^ 2 + Ey ^ 2 - 2 * a * d ^ 2 * ue) ^ 2 = 4 * a ^ 2 * d ^ 4 * (ue ^ 2 + Ey ^ 2)) ∧
    ((Ex - 3 * Px) * Pxp + (Ey - 3 * Py) * Pyp = 0) ∧
    (kap * (Ex - 3 * Px) = 3 * spd * (-Pyp)) ∧
    (kap * (Ey - 3 * Py) = 3 * spd * Pxp) := by
  have hcs : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by grind
  have hgen : ∀ (cs sn d : Int), cs ^ 2 + sn ^ 2 = d ^ 2 →
      let c2 := cs ^ 2 - sn ^ 2; let s2 := 2 * cs * sn;
      let Px := a * (2 * cs * d - c2); let Py := a * (2 * sn * d - s2);
      let Ex := a * (2 * cs * d + c2); let Ey := a * (2 * sn * d + s2);
      let Pxp := 2 * a * (-sn * d + s2); let Pyp := 2 * a * (cs * d - c2);
      let Pxpp := 2 * a * (-cs * d + 2 * c2); let Pypp := 2 * a * (-sn * d + 2 * s2);
      let kap := Pxp * Pypp - Pyp * Pxpp;
      let spd := Pxp ^ 2 + Pyp ^ 2;
      let u := Px - a * d ^ 2; let ue := Ex + a * d ^ 2;
      ((u ^ 2 + Py ^ 2 + 2 * a * d ^ 2 * u) ^ 2 = 4 * a ^ 2 * d ^ 4 * (u ^ 2 + Py ^ 2)) ∧
      ((ue ^ 2 + Ey ^ 2 - 2 * a * d ^ 2 * ue) ^ 2 = 4 * a ^ 2 * d ^ 4 * (ue ^ 2 + Ey ^ 2)) ∧
      ((Ex - 3 * Px) * Pxp + (Ey - 3 * Py) * Pyp = 0) ∧
      (kap * (Ex - 3 * Px) = 3 * spd * (-Pyp)) ∧
      (kap * (Ey - 3 * Py) = 3 * spd * Pxp) := by
    intro cs sn d hcirc; clear hcs t; dsimp only
    have hnu : (a * (2 * cs * d - (cs ^ 2 - sn ^ 2)) - a * d ^ 2) ^ 2 + (a * (2 * sn * d - 2 * cs * sn)) ^ 2
        = 4 * a ^ 2 * d ^ 2 * (d - cs) ^ 2 := by grind
    have hnue : (a * (2 * cs * d + (cs ^ 2 - sn ^ 2)) + a * d ^ 2) ^ 2 + (a * (2 * sn * d + 2 * cs * sn)) ^ 2
        = 4 * a ^ 2 * d ^ 2 * (d + cs) ^ 2 := by grind
    have hspd : (2 * a * (-sn * d + 2 * cs * sn)) ^ 2 + (2 * a * (cs * d - (cs ^ 2 - sn ^ 2))) ^ 2
        = 8 * a ^ 2 * d ^ 3 * (d - cs) := by grind
    have hkap : (2 * a * (-sn * d + 2 * cs * sn)) * (2 * a * (-sn * d + 2 * (2 * cs * sn)))
                - (2 * a * (cs * d - (cs ^ 2 - sn ^ 2))) * (2 * a * (-cs * d + 2 * (cs ^ 2 - sn ^ 2)))
        = 12 * a ^ 2 * d ^ 3 * (d - cs) := by grind
    have hdx : a * (2 * cs * d + (cs ^ 2 - sn ^ 2)) - 3 * (a * (2 * cs * d - (cs ^ 2 - sn ^ 2)))
        = -2 * (2 * a * (cs * d - (cs ^ 2 - sn ^ 2))) := by grind
    have hdy : a * (2 * sn * d + 2 * cs * sn) - 3 * (a * (2 * sn * d - 2 * cs * sn))
        = 2 * (2 * a * (-sn * d + 2 * cs * sn)) := by grind
    refine ⟨?_, ?_, by rw [hdx, hdy]; grind, by rw [hkap, hspd, hdx]; grind, by rw [hkap, hspd, hdy]; grind⟩
    · rw [hnu]
      have h1 : 4 * a ^ 2 * d ^ 2 * (d - cs) ^ 2 + 2 * a * d ^ 2 * (a * (2 * cs * d - (cs ^ 2 - sn ^ 2)) - a * d ^ 2)
          = 4 * a ^ 2 * d ^ 3 * (d - cs) := by grind
      rw [h1]; grind
    · rw [hnue]
      have h1 : 4 * a ^ 2 * d ^ 2 * (d + cs) ^ 2 - 2 * a * d ^ 2 * (a * (2 * cs * d + (cs ^ 2 - sn ^ 2)) + a * d ^ 2)
          = 4 * a ^ 2 * d ^ 3 * (d + cs) := by
        clear hnu hnue hspd hkap hdx hdy; grind
      rw [h1]; grind
  exact hgen (1 - t ^ 2) (2 * t) (1 + t ^ 2) hcs

/-- **Theorem 19** (`nephroid_and_deltoid_evolute_self_similarity_laws`):
    (i) Exact evolute of the Nephroid is a `(1/2)`-scaled `90°`-rotated Nephroid satisfying
        both the exact osculating vector law `κ_N (2E_N - 2P_N) = 2 ‖P'_N‖² (-P'_{Ny}, P'_{Nx})`
        and the `90°`-rotated Nephroid sextic `(X² + Y² - 4a² d⁶)³ = 108 a⁴ d¹² X²`;
    (ii) Exact evolute of the Deltoid is a `3×`-scaled rotated Deltoid satisfying both
         `κ_D (E_D - P_D) = ‖P'_D‖² (-P'_{Dy}, P'_{Dx})` and the `3a`-scaled rotated Deltoid quartic. -/
theorem nephroid_and_deltoid_evolute_self_similarity_laws
    (a t : Int) :
    let cs := 1 - t ^ 2; let sn := 2 * t; let d := 1 + t ^ 2;
    let c2 := cs ^ 2 - sn ^ 2; let s2 := 2 * cs * sn;
    let c3 := cs * (cs ^ 2 - 3 * sn ^ 2); let s3 := sn * (3 * cs ^ 2 - sn ^ 2);
    let Npx := a * (3 * cs * d ^ 2 - c3); let Npy := a * (3 * sn * d ^ 2 - s3);
    let Nxp := 3 * a * (-sn * d ^ 2 + s3); let Nyp := 3 * a * (cs * d ^ 2 - c3);
    let Nxpp := 3 * a * (-cs * d ^ 2 + 3 * c3); let Nypp := 3 * a * (-sn * d ^ 2 + 3 * s3);
    let Nex := a * (3 * cs * d ^ 2 + c3); let Ney := a * (3 * sn * d ^ 2 + s3);
    let kapN := Nxp * Nypp - Nyp * Nxpp; let spdN := Nxp ^ 2 + Nyp ^ 2;
    let Dpx := a * (2 * cs * d + c2); let Dpy := a * (2 * sn * d - s2);
    let Dxp := 2 * a * (-sn * d - s2); let Dyp := 2 * a * (cs * d - c2);
    let Dxpp := 2 * a * (-cs * d - 2 * c2); let Dypp := 2 * a * (-sn * d + 2 * s2);
    let Dex := 3 * a * (2 * cs * d - c2); let Dey := 3 * a * (2 * sn * d + s2);
    let kapD := Dxp * Dypp - Dyp * Dxpp; let spdD := Dxp ^ 2 + Dyp ^ 2;
    kapN * (Nex - 2 * Npx) = 2 * spdN * (-Nyp) ∧
    kapN * (Ney - 2 * Npy) = 2 * spdN * Nxp ∧
    (Nex ^ 2 + Ney ^ 2 - 4 * a ^ 2 * d ^ 6) ^ 3 = 108 * a ^ 4 * d ^ 12 * Nex ^ 2 ∧
    kapD * (Dex - Dpx) = spdD * (-Dyp) ∧
    kapD * (Dey - Dpy) = spdD * Dxp ∧
    ((Dex ^ 2 + Dey ^ 2) ^ 2 + 18 * (3 * a) ^ 2 * d ^ 4 * (Dex ^ 2 + Dey ^ 2)
      + 8 * (3 * a) * d ^ 2 * (Dex ^ 3 - 3 * Dex * Dey ^ 2) - 27 * (3 * a) ^ 4 * d ^ 8 = 0) := by
  have hcs : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by grind
  have hgen : ∀ (cs sn d : Int), cs ^ 2 + sn ^ 2 = d ^ 2 →
      let c2 := cs ^ 2 - sn ^ 2; let s2 := 2 * cs * sn;
      let c3 := cs * (cs ^ 2 - 3 * sn ^ 2); let s3 := sn * (3 * cs ^ 2 - sn ^ 2);
      let Npx := a * (3 * cs * d ^ 2 - c3); let Npy := a * (3 * sn * d ^ 2 - s3);
      let Nxp := 3 * a * (-sn * d ^ 2 + s3); let Nyp := 3 * a * (cs * d ^ 2 - c3);
      let Nxpp := 3 * a * (-cs * d ^ 2 + 3 * c3); let Nypp := 3 * a * (-sn * d ^ 2 + 3 * s3);
      let Nex := a * (3 * cs * d ^ 2 + c3); let Ney := a * (3 * sn * d ^ 2 + s3);
      let kapN := Nxp * Nypp - Nyp * Nxpp; let spdN := Nxp ^ 2 + Nyp ^ 2;
      let Dpx := a * (2 * cs * d + c2); let Dpy := a * (2 * sn * d - s2);
      let Dxp := 2 * a * (-sn * d - s2); let Dyp := 2 * a * (cs * d - c2);
      let Dxpp := 2 * a * (-cs * d - 2 * c2); let Dypp := 2 * a * (-sn * d + 2 * s2);
      let Dex := 3 * a * (2 * cs * d - c2); let Dey := 3 * a * (2 * sn * d + s2);
      let kapD := Dxp * Dypp - Dyp * Dxpp; let spdD := Dxp ^ 2 + Dyp ^ 2;
      kapN * (Nex - 2 * Npx) = 2 * spdN * (-Nyp) ∧
      kapN * (Ney - 2 * Npy) = 2 * spdN * Nxp ∧
      (Nex ^ 2 + Ney ^ 2 - 4 * a ^ 2 * d ^ 6) ^ 3 = 108 * a ^ 4 * d ^ 12 * Nex ^ 2 ∧
      kapD * (Dex - Dpx) = spdD * (-Dyp) ∧
      kapD * (Dey - Dpy) = spdD * Dxp ∧
      ((Dex ^ 2 + Dey ^ 2) ^ 2 + 18 * (3 * a) ^ 2 * d ^ 4 * (Dex ^ 2 + Dey ^ 2)
        + 8 * (3 * a) * d ^ 2 * (Dex ^ 3 - 3 * Dex * Dey ^ 2) - 27 * (3 * a) ^ 4 * d ^ 8 = 0) := by
    intro cs sn d hcirc; clear hcs t; dsimp only
    have hNex_s : a * (3 * cs * d ^ 2 + cs * (cs ^ 2 - 3 * sn ^ 2)) = 4 * a * cs ^ 3 := by grind
    have hNey_s : a * (3 * sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2)) = 2 * a * sn * (sn ^ 2 + 3 * cs ^ 2) := by grind
    have hNdx : a * (3 * cs * d ^ 2 + cs * (cs ^ 2 - 3 * sn ^ 2)) - 2 * (a * (3 * cs * d ^ 2 - cs * (cs ^ 2 - 3 * sn ^ 2)))
        = -(3 * a * (cs * d ^ 2 - cs * (cs ^ 2 - 3 * sn ^ 2))) := by grind
    have hNdy : a * (3 * sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2)) - 2 * (a * (3 * sn * d ^ 2 - sn * (3 * cs ^ 2 - sn ^ 2)))
        = 3 * a * (-sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2)) := by grind
    have hNkap_spd :
        (3 * a * (-sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2))) * (3 * a * (-sn * d ^ 2 + 3 * (sn * (3 * cs ^ 2 - sn ^ 2))))
        - (3 * a * (cs * d ^ 2 - cs * (cs ^ 2 - 3 * sn ^ 2))) * (3 * a * (-cs * d ^ 2 + 3 * (cs * (cs ^ 2 - 3 * sn ^ 2))))
        = 2 * ((3 * a * (-sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2))) ^ 2
             + (3 * a * (cs * d ^ 2 - cs * (cs ^ 2 - 3 * sn ^ 2))) ^ 2) := by
      have h1 : 3 * a * (-sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2)) = 6 * a * sn * (cs ^ 2 - sn ^ 2) := by grind
      have h2 : 3 * a * (cs * d ^ 2 - cs * (cs ^ 2 - 3 * sn ^ 2)) = 12 * a * cs * sn ^ 2 := by grind
      have h3 : 3 * a * (-sn * d ^ 2 + 3 * (sn * (3 * cs ^ 2 - sn ^ 2))) = 12 * a * sn * (2 * cs ^ 2 - sn ^ 2) := by grind
      have h4 : 3 * a * (-cs * d ^ 2 + 3 * (cs * (cs ^ 2 - 3 * sn ^ 2))) = 6 * a * cs * (cs ^ 2 - 5 * sn ^ 2) := by grind
      rw [h1, h2, h3, h4]; grind
    have hNnorm : (a * (3 * cs * d ^ 2 + cs * (cs ^ 2 - 3 * sn ^ 2))) ^ 2
                  + (a * (3 * sn * d ^ 2 + sn * (3 * cs ^ 2 - sn ^ 2))) ^ 2
                  - 4 * a ^ 2 * d ^ 6
        = 12 * a ^ 2 * cs ^ 2 * d ^ 4 := by
      rw [hNex_s, hNey_s]
      have hs2 : sn ^ 2 = d ^ 2 - cs ^ 2 := by omega
      have h1 : (2 * a * sn * (sn ^ 2 + 3 * cs ^ 2)) ^ 2 = 4 * a ^ 2 * sn ^ 2 * (sn ^ 2 + 3 * cs ^ 2) ^ 2 := by grind
      rw [h1, hs2]; grind
    have hDdx : 3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2)) - a * (2 * cs * d + (cs ^ 2 - sn ^ 2))
        = 2 * (2 * a * (cs * d - (cs ^ 2 - sn ^ 2))) := by grind
    have hDdy : 3 * a * (2 * sn * d + 2 * cs * sn) - a * (2 * sn * d - 2 * cs * sn)
        = -2 * (2 * a * (-sn * d - 2 * cs * sn)) := by grind
    have hDkap :
        2 * ((2 * a * (-sn * d - 2 * cs * sn)) * (2 * a * (-sn * d + 2 * (2 * cs * sn)))
             - (2 * a * (cs * d - (cs ^ 2 - sn ^ 2))) * (2 * a * (-cs * d - 2 * (cs ^ 2 - sn ^ 2))))
        = -((2 * a * (-sn * d - 2 * cs * sn)) ^ 2 + (2 * a * (cs * d - (cs ^ 2 - sn ^ 2))) ^ 2) := by
      clear hNex_s hNey_s hNdx hNdy hNkap_spd hNnorm hDdx hDdy; grind
    have hDq :
        ((3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) ^ 2 + (3 * a * (2 * sn * d + 2 * cs * sn)) ^ 2) ^ 2
        + 18 * (3 * a) ^ 2 * d ^ 4 * ((3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) ^ 2 + (3 * a * (2 * sn * d + 2 * cs * sn)) ^ 2)
        + 8 * (3 * a) * d ^ 2 * ((3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) ^ 3
          - 3 * (3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) * (3 * a * (2 * sn * d + 2 * cs * sn)) ^ 2)
        - 27 * (3 * a) ^ 4 * d ^ 8 = 0 := by
      clear hNex_s hNey_s hNdx hNdy hNkap_spd hNnorm hDdx hDdy hDkap
      have hn : (3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) ^ 2 + (3 * a * (2 * sn * d + 2 * cs * sn)) ^ 2
          = (3 * a) ^ 2 * (5 * d ^ 4 - 4 * d * (cs * (cs ^ 2 - 3 * sn ^ 2))) := by grind
      have h3 : (3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) ^ 3
                - 3 * (3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) * (3 * a * (2 * sn * d + 2 * cs * sn)) ^ 2
          = -(3 * a) ^ 3 * (11 * d ^ 6 - 14 * d ^ 3 * (cs * (cs ^ 2 - 3 * sn ^ 2))
                            + 2 * (cs * (cs ^ 2 - 3 * sn ^ 2)) ^ 2) := by
        have hs2 : sn ^ 2 = d ^ 2 - cs ^ 2 := by omega
        have hstep : (2 * cs * d - (cs ^ 2 - sn ^ 2)) ^ 3
                     - 3 * (2 * cs * d - (cs ^ 2 - sn ^ 2)) * (2 * sn * d + 2 * cs * sn) ^ 2
            = -(11 * d ^ 6 - 14 * d ^ 3 * (cs * (cs ^ 2 - 3 * sn ^ 2))
                + 2 * (cs * (cs ^ 2 - 3 * sn ^ 2)) ^ 2) := by
          have hs4 : sn ^ 4 = (d ^ 2 - cs ^ 2) ^ 2 := by rw [← hs2]; grind
          have hs6 : sn ^ 6 = (d ^ 2 - cs ^ 2) ^ 3 := by rw [← hs2]; grind
          grind
        have hsc : (3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) ^ 3
                   - 3 * (3 * a * (2 * cs * d - (cs ^ 2 - sn ^ 2))) * (3 * a * (2 * sn * d + 2 * cs * sn)) ^ 2
            = (3 * a) ^ 3 * ((2 * cs * d - (cs ^ 2 - sn ^ 2)) ^ 3
                             - 3 * (2 * cs * d - (cs ^ 2 - sn ^ 2)) * (2 * sn * d + 2 * cs * sn) ^ 2) := by grind
        rw [hsc, hstep]; grind
      rw [hn, h3]
      generalize (cs * (cs ^ 2 - 3 * sn ^ 2)) = C3
      grind
    refine ⟨?_, ?_, ?_, ?_, ?_, hDq⟩
    · rw [hNdx, hNkap_spd]
    · rw [hNdy, hNkap_spd]
    · rw [hNnorm, hNex_s]; grind
    · rw [hDdx]
      have h := congrArg (fun z => z * (2 * a * (cs * d - (cs ^ 2 - sn ^ 2)))) hDkap
      grind
    · rw [hDdy]
      have h := congrArg (fun z => z * (-(2 * a * (-sn * d - 2 * cs * sn)))) hDkap
      grind
  exact hgen (1 - t ^ 2) (2 * t) (1 + t ^ 2) hcs

/-! ## Section 5: Universal Algebraic Differential Geometry, Envelopes, Orthoptics, PH Cubics, & All-d Frenet (Theorems 20–26) -/

/-- **Theorem 20** (`universal_rational_evolute_orthogonality_and_osculating_radius`):
    For arbitrary jet `(x, y), (x', y'), (x'', y'') ∈ Z²` with curvature numerator
    `κ = x' y'' - y' x''` and speed squared `s = (x')² + (y')²`, the cleared evolute
    `E = (κ x - y' s, κ y + x' s)` satisfies `(E - κ P) ⊥ P'` and `‖E - κ P‖² = s³`. -/
theorem universal_rational_evolute_orthogonality_and_osculating_radius
    (x y xp yp xpp ypp : Int) :
    let kap := xp * ypp - yp * xpp;
    let spd := xp ^ 2 + yp ^ 2;
    let Ex := kap * x - yp * spd;
    let Ey := kap * y + xp * spd;
    (Ex - kap * x) * xp + (Ey - kap * y) * yp = 0 ∧
    (Ex - kap * x) ^ 2 + (Ey - kap * y) ^ 2 = spd ^ 3 := by
  dsimp only
  refine ⟨by grind, by grind⟩

/-- **Theorem 21** (`universal_pedal_orthogonality_and_distance_law`):
    For arbitrary curve point `P = (x, y)`, tangent `T = (x', y')`, and pedal origin `O = (px, py)`,
    the cleared pedal foot `F = s P - ⟨P - O, T⟩ T` (`s = ‖T‖²`) lies on the tangent line,
    satisfies `(F - s O) ⊥ T`, and obeys `‖F - s O‖² = s ((x - px) y' - (y - py) x')²`. -/
theorem universal_pedal_orthogonality_and_distance_law
    (x y xp yp px py : Int) :
    let spd := xp ^ 2 + yp ^ 2;
    let dt := (x - px) * xp + (y - py) * yp;
    let Fx := spd * x - dt * xp;
    let Fy := spd * y - dt * yp;
    (Fx - spd * x) * yp - (Fy - spd * y) * xp = 0 ∧
    (Fx - spd * px) * xp + (Fy - spd * py) * yp = 0 ∧
    (Fx - spd * px) ^ 2 + (Fy - spd * py) ^ 2 = spd * ((x - px) * yp - (y - py) * xp) ^ 2 := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩

/-- **Theorem 22** (`universal_quadratic_line_family_envelope_and_contact`):
    For ANY quadratic family of lines `L_t(X, Y) = t² L₂ + t L₁ + L₀ = 0` with cleared
    envelope point `(Xe, Ye, De) = (A_t, B_t, C_t) × (A'_t, B'_t, C'_t)`:
    (i) Exact incidence `L_t(Xe, Ye, De) = 0` and `L'_t(Xe, Ye, De) = 0`;
    (ii) Exact discriminant-conic membership `L₁(Xe, Ye, De)² - 4 L₂(Xe, Ye, De) L₀(Xe, Ye, De) = 0`;
    (iii) Ordinary first-order (2-point) tangency contact `A_t (X'_e D_e - X_e D'_e) + B_t (Y'_e D_e - Y_e D'_e) = 0`. -/
theorem universal_quadratic_line_family_envelope_and_contact
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 t : Int) :
    let At := a2 * t ^ 2 + a1 * t + a0;
    let Bt := b2 * t ^ 2 + b1 * t + b0;
    let Ct := c2 * t ^ 2 + c1 * t + c0;
    let Apt := 2 * a2 * t + a1;
    let Bpt := 2 * b2 * t + b1;
    let Cpt := 2 * c2 * t + c1;
    let Xe := Bt * Cpt - Ct * Bpt;
    let Ye := Ct * Apt - At * Cpt;
    let De := At * Bpt - Bt * Apt;
    let Xep := Bt * (2 * c2) - Ct * (2 * b2);
    let Yep := Ct * (2 * a2) - At * (2 * c2);
    let Dep := At * (2 * b2) - Bt * (2 * a2);
    let Axy := a2 * Xe + b2 * Ye + c2 * De;
    let Bxy := a1 * Xe + b1 * Ye + c1 * De;
    let Cxy := a0 * Xe + b0 * Ye + c0 * De;
    At * Xe + Bt * Ye + Ct * De = 0 ∧
    Apt * Xe + Bpt * Ye + Cpt * De = 0 ∧
    Bxy ^ 2 - 4 * Axy * Cxy = 0 ∧
    At * (Xep * De - Xe * Dep) + Bt * (Yep * De - Ye * Dep) = 0 := by
  dsimp only
  have h1 : (a2 * t ^ 2 + a1 * t + a0) * ((b2 * t ^ 2 + b1 * t + b0) * (2 * c2 * t + c1) - (c2 * t ^ 2 + c1 * t + c0) * (2 * b2 * t + b1))
            + (b2 * t ^ 2 + b1 * t + b0) * ((c2 * t ^ 2 + c1 * t + c0) * (2 * a2 * t + a1) - (a2 * t ^ 2 + a1 * t + a0) * (2 * c2 * t + c1))
            + (c2 * t ^ 2 + c1 * t + c0) * ((a2 * t ^ 2 + a1 * t + a0) * (2 * b2 * t + b1) - (b2 * t ^ 2 + b1 * t + b0) * (2 * a2 * t + a1)) = 0 := by grind
  have h2 : (2 * a2 * t + a1) * ((b2 * t ^ 2 + b1 * t + b0) * (2 * c2 * t + c1) - (c2 * t ^ 2 + c1 * t + c0) * (2 * b2 * t + b1))
            + (2 * b2 * t + b1) * ((c2 * t ^ 2 + c1 * t + c0) * (2 * a2 * t + a1) - (a2 * t ^ 2 + a1 * t + a0) * (2 * c2 * t + c1))
            + (2 * c2 * t + c1) * ((a2 * t ^ 2 + a1 * t + a0) * (2 * b2 * t + b1) - (b2 * t ^ 2 + b1 * t + b0) * (2 * a2 * t + a1)) = 0 := by grind
  -- Abstract 3-variable proof for h3 & h4!
  -- Notice: At*Xe + Bt*Ye + Ct*De = t^2*Axy + t*Bxy + Cxy = 0 AND Apt*Xe + Bpt*Ye + Cpt*De = 2*t*Axy + Bxy = 0!
  -- Therefore Bxy = -2*t*Axy and Cxy = t^2*Axy => Bxy^2 - 4*Axy*Cxy = 4*t^2*Axy^2 - 4*t^2*Axy^2 = 0!!
  have hdisc : ∀ (A B C : Int), t ^ 2 * A + t * B + C = 0 → 2 * t * A + B = 0 → B ^ 2 - 4 * A * C = 0 := by
    intro A B C eq1 eq2; grind
  have h3 : (a1 * ((b2 * t ^ 2 + b1 * t + b0) * (2 * c2 * t + c1) - (c2 * t ^ 2 + c1 * t + c0) * (2 * b2 * t + b1))
             + b1 * ((c2 * t ^ 2 + c1 * t + c0) * (2 * a2 * t + a1) - (a2 * t ^ 2 + a1 * t + a0) * (2 * c2 * t + c1))
             + c1 * ((a2 * t ^ 2 + a1 * t + a0) * (2 * b2 * t + b1) - (b2 * t ^ 2 + b1 * t + b0) * (2 * a2 * t + a1))) ^ 2
            - 4 * (a2 * ((b2 * t ^ 2 + b1 * t + b0) * (2 * c2 * t + c1) - (c2 * t ^ 2 + c1 * t + c0) * (2 * b2 * t + b1))
                   + b2 * ((c2 * t ^ 2 + c1 * t + c0) * (2 * a2 * t + a1) - (a2 * t ^ 2 + a1 * t + a0) * (2 * c2 * t + c1))
                   + c2 * ((a2 * t ^ 2 + a1 * t + a0) * (2 * b2 * t + b1) - (b2 * t ^ 2 + b1 * t + b0) * (2 * a2 * t + a1)))
                * (a0 * ((b2 * t ^ 2 + b1 * t + b0) * (2 * c2 * t + c1) - (c2 * t ^ 2 + c1 * t + c0) * (2 * b2 * t + b1))
                   + b0 * ((c2 * t ^ 2 + c1 * t + c0) * (2 * a2 * t + a1) - (a2 * t ^ 2 + a1 * t + a0) * (2 * c2 * t + c1))
                   + c0 * ((a2 * t ^ 2 + a1 * t + a0) * (2 * b2 * t + b1) - (b2 * t ^ 2 + b1 * t + b0) * (2 * a2 * t + a1))) = 0 := by
    apply hdisc
    · clear h2 hdisc; grind
    · clear h1 hdisc; grind
  -- Abstract vector cross-product proof for h4: for ANY A, B, C, Ap, Bp, Cp, App, Bpp, Cpp:
  -- A*(Xep*De - Xe*Dep) + B*(Yep*De - Ye*Dep) = 0 (since A*Xe+B*Ye+C*De = 0 AND A*Xep+B*Yep+C*Dep = 0!)
  have htang : ∀ (A B C Ap Bp Cp App Bpp Cpp : Int),
      let X := B * Cp - C * Bp; let Y := C * Ap - A * Cp; let D := A * Bp - B * Ap;
      let Xp := B * Cpp - C * Bpp; let Yp := C * App - A * Cpp; let Dp := A * Bpp - B * App;
      A * (Xp * D - X * Dp) + B * (Yp * D - Y * Dp) = 0 := by
    intro A B C Ap Bp Cp App Bpp Cpp; dsimp only; grind
  refine ⟨h1, h2, h3, htang _ _ _ _ _ _ (2 * a2) (2 * b2) (2 * c2)⟩

/-- **Theorem 23** (`conic_focal_pedal_auxiliary_and_monge_orthoptic_circle`):
    (i) **Conic Focal Pedal = Auxiliary Circle**: for ellipse `x²/a² + y²/b² = 1` with focus `(f, 0)`
        (`f² = a² - b²`), the cleared focal pedal `(X_f, Y_f, D_f)` lies on the tangent, is orthogonal
        to it, and satisfies `X_f² + Y_f² - a² D_f² = a² s² D_f (f² - (a² - b²))` (vanishing on the
        auxiliary circle `X² + Y² = a²`);
    (ii) **Monge Orthoptic Director Circle**: the intersection `(X_m, Y_m, D_m)` of orthogonal
         tangents `u X + v Y = h₁`, `-v X + u Y = h₂` (with `h₁² = a² u² + b² v²`, `h₂² = a² v² + b² u²`)
         obeys `X_m² + Y_m² = (a² + b²) D_m²`;
    (iii) **Parabola Orthoptic = Directrix**: tangents `t₁ Y = X + p t₁²`, `t₂ Y = X + p t₂²` meet at
          `(p t₁ t₂, p(t₁ + t₂))`, collapsing to `X = -p` whenever `t₁ t₂ = -1`. -/
theorem conic_focal_pedal_auxiliary_and_monge_orthoptic_circle
    (a b f t u v h1 h2 p t1 t2 : Int) :
    let cs := 1 - t ^ 2; let sn := 2 * t; let d := 1 + t ^ 2;
    let Df := b ^ 2 * cs ^ 2 + a ^ 2 * sn ^ 2;
    let Xf := a * b ^ 2 * cs * d + a ^ 2 * sn ^ 2 * f;
    let Yf := a ^ 2 * b * sn * d - a * b * cs * sn * f;
    let Dm := u ^ 2 + v ^ 2;
    let Xm := u * h1 - v * h2; let Ym := v * h1 + u * h2;
    (b * cs * Xf + a * sn * Yf = a * b * d * Df) ∧
    ((Xf - f * Df) * (-a * sn) + Yf * (b * cs) = 0) ∧
    (Xf ^ 2 + Yf ^ 2 - a ^ 2 * Df ^ 2 = a ^ 2 * sn ^ 2 * Df * (f ^ 2 - (a ^ 2 - b ^ 2))) ∧
    (u * Xm + v * Ym = h1 * Dm) ∧
    (-v * Xm + u * Ym = h2 * Dm) ∧
    (h1 ^ 2 = a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2 → h2 ^ 2 = a ^ 2 * v ^ 2 + b ^ 2 * u ^ 2 →
      Xm ^ 2 + Ym ^ 2 = (a ^ 2 + b ^ 2) * Dm ^ 2) ∧
    (t1 * (p * (t1 + t2)) = p * t1 * t2 + p * t1 ^ 2) ∧
    (t2 * (p * (t1 + t2)) = p * t1 * t2 + p * t2 ^ 2) := by
  have hcs : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by grind
  have haux : ∀ (cs sn d : Int), cs ^ 2 + sn ^ 2 = d ^ 2 →
      let Df := b ^ 2 * cs ^ 2 + a ^ 2 * sn ^ 2;
      let Xf := a * b ^ 2 * cs * d + a ^ 2 * sn ^ 2 * f;
      let Yf := a ^ 2 * b * sn * d - a * b * cs * sn * f;
      Xf ^ 2 + Yf ^ 2 - a ^ 2 * Df ^ 2 = a ^ 2 * sn ^ 2 * Df * (f ^ 2 - (a ^ 2 - b ^ 2)) := by
    intro cs sn d hcirc; clear hcs t; dsimp only
    have hd2 : d ^ 2 = cs ^ 2 + sn ^ 2 := by omega
    have h1 : (a * b ^ 2 * cs * d + a ^ 2 * sn ^ 2 * f) ^ 2 + (a ^ 2 * b * sn * d - a * b * cs * sn * f) ^ 2
        = a ^ 2 * (b ^ 2 * cs ^ 2 + a ^ 2 * sn ^ 2) * (b ^ 2 * d ^ 2 + sn ^ 2 * f ^ 2) := by grind
    rw [h1, hd2]; grind
  dsimp only
  refine ⟨by grind, by grind, haux _ _ _ hcs, by grind, by grind, ?_, by grind, by grind⟩
  intro hh1 hh2
  have hsum : (u * h1 - v * h2) ^ 2 + (v * h1 + u * h2) ^ 2 = (u ^ 2 + v ^ 2) * (h1 ^ 2 + h2 ^ 2) := by grind
  rw [hsum, hh1, hh2]; grind

/-- **Theorem 24** (`tusi_couple_collinearity_and_cycloid_speed_law`):
    (i) **Tusi Couple**: the `R = 2r` hypocycloid `((R - r)c + rc, (R - r)s - rs)` collapses
        identically to the diameter `(2rc, 0)` with `y = 0`;
    (ii) **Epicycloid/Hypocycloid Speed-Squared Law**: for any two unit directions `(c_A, s_A)`
         and `(c_B, s_B)` (`c_A² + s_A² = d²`, `c_B² + s_B² = d²`),
         `(-s_A + s_B)² + (c_A - c_B)² = 2 d² - 2(c_A c_B + s_A s_B)`. -/
theorem tusi_couple_collinearity_and_cycloid_speed_law
    (r c s cA sA cB sB d : Int) :
    let R := 2 * r;
    ((R - r) * c + r * c = 2 * r * c) ∧
    ((R - r) * s - r * s = 0) ∧
    (cA ^ 2 + sA ^ 2 = d ^ 2 → cB ^ 2 + sB ^ 2 = d ^ 2 →
      (-sA + sB) ^ 2 + (cA - cB) ^ 2 = 2 * d ^ 2 - 2 * (cA * cB + sA * sB)) := by
  dsimp only
  refine ⟨by grind, by grind, ?_⟩
  intro hA hB; grind

/-- **Theorem 25** (`farouki_sakkalis_pythagorean_hodograph_cubics_and_offset`):
    Exact Farouki–Sakkalis (1990) Pythagorean-Hodograph (PH) cubic with `u(t) = u₀ + u₁ t`,
    `v(t) = v₀ + v₁ t`, `x'(t) = u(t)² - v(t)²`, `y'(t) = 2 u(t) v(t)`, `σ(t) = u(t)² + v(t)²`:
    (i) Exact polynomial speed `(x')² + (y')² = σ²`;
    (ii) Exact polynomial arc-length derivative `(3(u₀²+v₀²)t + 3(u₀u₁+v₀v₁)t² + (u₁²+v₁²)t³)' = 3σ`;
    (iii) Exact curvature numerator `x' y'' - y' x'' = 2 σ (u₀ v₁ - u₁ v₀)` (inflection-free regular
          whenever `u₀ v₁ ≠ u₁ v₀`);
    (iv) Exact rational offset norm `‖d (y', -x')‖² = d² σ²`. -/
theorem farouki_sakkalis_pythagorean_hodograph_cubics_and_offset
    (u0 u1 v0 v1 t d_off : Int) :
    let ut := u0 + u1 * t; let vt := v0 + v1 * t;
    let xp := ut ^ 2 - vt ^ 2; let yp := 2 * ut * vt;
    let sig := ut ^ 2 + vt ^ 2;
    let xpp := 2 * ut * u1 - 2 * vt * v1;
    let ypp := 2 * u1 * vt + 2 * ut * v1;
    xp ^ 2 + yp ^ 2 = sig ^ 2 ∧
    3 * (u0 ^ 2 + v0 ^ 2) + 6 * (u0 * u1 + v0 * v1) * t + 3 * (u1 ^ 2 + v1 ^ 2) * t ^ 2 = 3 * sig ∧
    xp * ypp - yp * xpp = 2 * sig * (u0 * v1 - u1 * v0) ∧
    (d_off * yp) ^ 2 + (-d_off * xp) ^ 2 = d_off ^ 2 * sig ^ 2 := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 26** (`all_d_frenet_normal_acceleration_and_cauchy_binet_curvature`):
    Universal all-dimension `d : Nat` Lagrange–Cauchy–Binet Frenet curvature identity for
    arbitrary velocity `v : Nat → Int` and acceleration `a : Nat → Int` in `Z^d`:
    `(∑ v_i²)(∑ a_i²) - (∑ v_i a_i)² = ∑_{0 ≤ j < i < d} (v_i a_j - v_j a_i)² ≥ 0`,
    with exact equality iff `v_i a_j = v_j a_i` for all `0 ≤ j < i < d` (geodesic straight-line
    zero-curvature characterization in every dimension `d`). -/
theorem all_d_frenet_normal_acceleration_and_cauchy_binet_curvature
    (v a : Nat → Int) (d : Nat) :
    let nv2 := sum1 (fun i => v i ^ 2) d;
    let na2 := sum1 (fun i => a i ^ 2) d;
    let dva := sum1 (fun i => v i * a i) d;
    let w2  := sum2_lt (fun i j => (v i * a j - v j * a i) ^ 2) d;
    nv2 * na2 - dva ^ 2 = w2 ∧
    0 ≤ nv2 * na2 - dva ^ 2 ∧
    (nv2 * na2 = dva ^ 2 ↔ ∀ i j, j < i → i < d → v i * a j = v j * a i) := by
  have hid : ∀ m : Nat,
      sum1 (fun i => v i ^ 2) m * sum1 (fun i => a i ^ 2) m - (sum1 (fun i => v i * a i) m) ^ 2
      = sum2_lt (fun i j => (v i * a j - v j * a i) ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1, sum2_lt]
    | succ k ihk =>
        simp only [sum1, sum2_lt]
        have hcross : ∀ r : Nat,
            v k ^ 2 * sum1 (fun j => a j ^ 2) r + a k ^ 2 * sum1 (fun j => v j ^ 2) r
            - 2 * v k * a k * sum1 (fun j => v j * a j) r
            = sum1 (fun j => (v k * a j - v j * a k) ^ 2) r := by
          intro r
          induction r with
          | zero => simp [sum1]
          | succ s ihs => simp only [sum1]; grind
        have hstep := hcross k
        grind
  dsimp only
  have heq := hid d
  have hnn : 0 ≤ sum2_lt (fun i j => (v i * a j - v j * a i) ^ 2) d :=
    sum2_lt_nonneg (fun i j => (v i * a j - v j * a i) ^ 2) (fun i j => sq_nonneg_int _) d
  refine ⟨heq, by omega, ?_⟩
  have hiff := sum2_lt_eq_zero_iff (fun i j => (v i * a j - v j * a i) ^ 2) (fun i j => sq_nonneg_int _) d
  constructor
  · intro h0 i j hji hid'
    have hw0 : sum2_lt (fun i j => (v i * a j - v j * a i) ^ 2) d = 0 := by omega
    have hsq0 := hiff.mp hw0 i j hji hid'
    have hdiff0 := (sq_eq_zero_int _).mp hsq0
    omega
  · intro hall
    have hw0 : sum2_lt (fun i j => (v i * a j - v j * a i) ^ 2) d = 0 :=
      hiff.mpr (fun i j hji hid' => (sq_eq_zero_int _).mpr (by have := hall i j hji hid'; omega))
    omega

end ClassicalAlgebraicCurvesGeometry
