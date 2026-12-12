// Simplex Method Calculator
// The files are connected in index.html:
// <link rel="stylesheet" href="style.css">
// <script src="script.js"></script>

// Exact fraction arithmetic using BigInt.
function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) [a, b] = [b, a % b];
  return a || 1n;
}

class Fraction {
  constructor(n, d = 1n) {
    n = BigInt(n);
    d = BigInt(d);
    if (d === 0n) throw new Error("Division by zero.");
    if (d < 0n) { n = -n; d = -d; }
    const g = gcd(n, d);
    this.n = n / g;
    this.d = d / g;
  }
  add(b) { return new Fraction(this.n * b.d + b.n * this.d, this.d * b.d); }
  sub(b) { return new Fraction(this.n * b.d - b.n * this.d, this.d * b.d); }
  mul(b) { return new Fraction(this.n * b.n, this.d * b.d); }
  div(b) { return new Fraction(this.n * b.d, this.d * b.n); }
  neg() { return new Fraction(-this.n, this.d); }
  isZero() { return this.n === 0n; }
  isNegative() { return this.n < 0n; }
  toString() {
    if (this.d === 1n) return this.n.toString();
    return `${this.n}/${this.d}`;
  }
}

const F = (n, d = 1n) => new Fraction(n, d);
const zero = () => F(0);
const one = () => F(1);

const variableCountEl = document.getElementById("variableCount");
const constraintCountEl = document.getElementById("constraintCount");
const objectiveInputs = document.getElementById("objectiveInputs");
const constraintInputs = document.getElementById("constraintInputs");
const errorMessage = document.getElementById("errorMessage");
const results = document.getElementById("results");

function makeCoefficientInput(label, value = 0) {
  const wrapper = document.createElement("label");
  wrapper.className = "coefficient";
  wrapper.innerHTML = `<span>${label}</span>`;
  const input = document.createElement("input");
  input.type = "number";
  input.step = "any";
  input.value = value;
  input.className = "coefficient-value";
  input.setAttribute("aria-label", label);
  wrapper.appendChild(input);
  return wrapper;
}

function buildInputs(objectiveValues = null, constraintValues = null) {
  const n = Math.max(1, Math.min(8, Number(variableCountEl.value) || 1));
  const m = Math.max(1, Math.min(8, Number(constraintCountEl.value) || 1));
  variableCountEl.value = n;
  constraintCountEl.value = m;

  objectiveInputs.innerHTML = "";
  for (let j = 0; j < n; j++) {
    objectiveInputs.appendChild(makeCoefficientInput(`x${j + 1}`, objectiveValues?.[j] ?? 0));
  }

  constraintInputs.innerHTML = "";
  for (let i = 0; i < m; i++) {
    const row = document.createElement("div");
    row.className = "constraint-row";
    row.innerHTML = `<span class="row-name">C${i + 1}</span>`;
    for (let j = 0; j < n; j++) {
      row.appendChild(makeCoefficientInput(`x${j + 1}`, constraintValues?.[i]?.[j] ?? 0));
    }
    const operator = document.createElement("span");
    operator.className = "operator";
    operator.textContent = "≤";
    row.appendChild(operator);
    row.appendChild(makeCoefficientInput("RHS", constraintValues?.[i]?.[n] ?? 0));
    constraintInputs.appendChild(row);
  }
}

function readNumber(input, label) {
  const value = input.value.trim();
  if (value === "" || !Number.isFinite(Number(value))) {
    throw new Error(`Please enter a valid number for ${label}.`);
  }
  // Convert decimal input into an exact fraction.
  const parts = value.split(".");
  if (parts.length === 1) return F(BigInt(value));
  const decimals = parts[1].length;
  const denominator = 10n ** BigInt(decimals);
  const numerator = BigInt(parts[0] || "0") * denominator +
    (value.startsWith("-") ? -1n : 1n) * BigInt(parts[1] || "0");
  return F(numerator, denominator);
}

function readProblem() {
  const n = Number(variableCountEl.value);
  const m = Number(constraintCountEl.value);
  const c = [...objectiveInputs.querySelectorAll("input")].map((input, i) =>
    readNumber(input, `objective coefficient x${i + 1}`));

  const rows = [...constraintInputs.querySelectorAll(".constraint-row")];
  const A = [];
  const b = [];
  rows.forEach((row, i) => {
    const values = [...row.querySelectorAll("input")].map((input, j) =>
      readNumber(input, `constraint ${i + 1}, value ${j + 1}`));
    A.push(values.slice(0, n));
    b.push(values[n]);
    if (b[i].isNegative()) {
      throw new Error(`Constraint ${i + 1} has a negative RHS. Please use a non-negative RHS.`);
    }
  });
  return { n, m, c, A, b };
}

function cloneTableau(tableau) {
  return tableau.map(row => row.slice());
}

function solveSimplex({ n, m, c, A, b }) {
  const totalVars = n + m;
  // Tableau rows: constraints followed by objective row.
  // Objective row starts as -c for a maximization problem.
  const T = [];
  for (let i = 0; i < m; i++) {
    const row = Array.from({ length: totalVars + 1 }, zero);
    for (let j = 0; j < n; j++) row[j] = A[i][j];
    row[n + i] = one();
    row[totalVars] = b[i];
    T.push(row);
  }
  const objective = Array.from({ length: totalVars + 1 }, zero);
  for (let j = 0; j < n; j++) objective[j] = c[j].neg();
  T.push(objective);

  const basis = Array.from({ length: m }, (_, i) => n + i);
  const steps = [{ tableau: cloneTableau(T), basis: basis.slice(), entering: null, leaving: null }];
  let iterations = 0;

  while (true) {
    const obj = T[m];
    let entering = -1;
    for (let j = 0; j < totalVars; j++) {
      if (obj[j].isNegative()) { entering = j; break; }
    }
    if (entering === -1) break;

    let leaving = -1;
    let bestRatio = null;
    for (let i = 0; i < m; i++) {
      if (T[i][entering].n > 0n) {
        const ratio = T[i][totalVars].div(T[i][entering]);
        if (leaving === -1 || ratio.n * bestRatio.d < bestRatio.n * ratio.d) {
          bestRatio = ratio;
          leaving = i;
        }
      }
    }
    if (leaving === -1) return { status: "unbounded", steps };

    const pivot = T[leaving][entering];
    T[leaving] = T[leaving].map(value => value.div(pivot));

    for (let i = 0; i <= m; i++) {
      if (i === leaving) continue;
      const factor = T[i][entering];
      if (!factor.isZero()) {
        T[i] = T[i].map((value, j) => value.sub(factor.mul(T[leaving][j])));
      }
    }

    basis[leaving] = entering;
    iterations++;
    steps.push({
      tableau: cloneTableau(T),
      basis: basis.slice(),
      entering,
      leaving,
      pivot: pivot.toString()
    });

    if (iterations > 100) return { status: "limit", steps };
  }

  const values = Array.from({ length: totalVars }, zero);
  for (let i = 0; i < m; i++) values[basis[i]] = T[i][totalVars];
  return {
    status: "optimal",
    steps,
    values: values.slice(0, n),
    objective: T[m][totalVars]
  };
}

function renderTableau(step, index, n, m) {
  const totalVars = n + m;
  const names = [
    ...Array.from({ length: n }, (_, i) => `x${i + 1}`),
    ...Array.from({ length: m }, (_, i) => `s${i + 1}`)
  ];
  const table = document.createElement("div");
  table.className = "step";
  const heading = document.createElement("h3");
  heading.textContent = `Tableau ${index}`;
  table.appendChild(heading);

  const wrap = document.createElement("div");
  wrap.className = "table-wrap";
  const tbl = document.createElement("table");
  const thead = document.createElement("thead");
  const headerRow = document.createElement("tr");
  ["Basic variable", ...names, "RHS"].forEach(name => {
    const th = document.createElement("th");
    th.textContent = name;
    headerRow.appendChild(th);
  });
  thead.appendChild(headerRow);
  tbl.appendChild(thead);

  const tbody = document.createElement("tbody");
  step.tableau.forEach((row, i) => {
    const tr = document.createElement("tr");
    const label = document.createElement("td");
    label.textContent = i === m ? "Z" : names[step.basis[i]];
    tr.appendChild(label);
    row.forEach(value => {
      const td = document.createElement("td");
      td.textContent = value.toString();
      tr.appendChild(td);
    });
    tbody.appendChild(tr);
  });
  tbl.appendChild(tbody);
  wrap.appendChild(tbl);
  table.appendChild(wrap);

  if (step.entering !== null) {
    const note = document.createElement("p");
    note.className = "pivot-note";
    note.textContent = `Entering variable: ${names[step.entering]} · Leaving row: ${step.leaving + 1} · Pivot element: ${step.pivot}`;
    table.appendChild(note);
  } else {
    const note = document.createElement("p");
    note.className = "pivot-note";
    note.textContent = "Initial tableau.";
    table.appendChild(note);
  }
  return table;
}

function showResults(problem, result) {
  const summary = document.getElementById("solutionSummary");
  const steps = document.getElementById("tableauSteps");
  summary.innerHTML = "";
  steps.innerHTML = "";

  if (result.status === "unbounded") {
    summary.textContent = "The problem is unbounded. The objective value can increase without limit.";
  } else if (result.status === "limit") {
    summary.textContent = "Stopped after 100 iterations to prevent an endless calculation.";
  } else {
    const heading = document.createElement("div");
    heading.innerHTML = `<strong>Optimal solution found</strong>`;
    summary.appendChild(heading);
    result.values.forEach((value, i) => {
      const line = document.createElement("div");
      line.textContent = `x${i + 1} = ${value.toString()}`;
      summary.appendChild(line);
    });
    const z = document.createElement("div");
    z.innerHTML = `<strong>Maximum Z = ${result.objective.toString()}</strong>`;
    summary.appendChild(z);
  }

  result.steps.forEach((step, i) => {
    steps.appendChild(renderTableau(step, i, problem.n, problem.m));
  });
  document.getElementById("statusText").textContent =
    `${result.steps.length} tableau(s) displayed. All calculations use exact fractions.`;
  results.hidden = false;
}

document.getElementById("buildBtn").addEventListener("click", () => {
  try {
    buildInputs();
    errorMessage.textContent = "";
    results.hidden = true;
  } catch (error) {
    errorMessage.textContent = error.message;
  }
});

document.getElementById("solveBtn").addEventListener("click", () => {
  try {
    errorMessage.textContent = "";
    const problem = readProblem();
    const result = solveSimplex(problem);
    showResults(problem, result);
  } catch (error) {
    errorMessage.textContent = error.message;
    results.hidden = true;
  }
});

document.getElementById("exampleBtn").addEventListener("click", () => {
  variableCountEl.value = 2;
  constraintCountEl.value = 2;
  buildInputs([3, 5], [[1, 0, 4], [0, 2, 12]]);
  // A familiar example with two decision variables and two slack variables.
  errorMessage.textContent = "";
  results.hidden = true;
});

buildInputs([3, 5], [[1, 0, 4], [0, 2, 12]]);
