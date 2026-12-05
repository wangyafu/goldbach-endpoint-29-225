# Goldbach Strong Exceptional Set Exact Endpoint (`29/225`) in Lean 4

> **Lean 4 形式化证明：强哥德巴赫例外集精确端点定理（$t = 29/225 = 0.12888\ldots$）与一致增长阶加性能量**
>
> *End-to-end Lean 4 formalization of the exact strong Goldbach exceptional-set endpoint theorem at exponent $t = 29/225$, including uniform growing-order additive energy lower bounds, with zero `sorry` and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).*

---

## 1. 主定理与数学内容

本仓库的端到端验收主定理为（见 [`b1/GoldbachB1/B1_Endpoint29_225.lean`](b1/GoldbachB1/B1_Endpoint29_225.lean)）：

```lean
GoldbachT12.B1.endpoint_29_225 : Endpoint.SumEndpoint (29 / 225)
```

令 $R(n)$ 为偶数 $n$ 写成两个素数之和的有序表示数，令 $L(X) = 1 + \log(2X)$。存在常数 $b, c, C, D > 0$，使得对所有充分大的整数 $X$，以下结论同时成立：

1. **例外集与少表示集精确端点计数**：设 $E(X)$ 为 $[4, X]$ 内没有哥德巴赫表示的偶数集合，$S_b(X)$ 为 $[X, 2X]$ 内满足 $R(n) \le b\,n / (\log n)^2$ 的偶数集合，则
   $$|E(X)| \le D\,X^{29/225} L(X)^C, \qquad |S_b(X)| \le X^{29/225} L(X)^C.$$
2. **一致增长阶加性能量**：设 $E_k(A)$ 计数 $A$ 中和相等的两组有序 $k$ 元组。对每个满足
   $$1 \le k \le c\,\frac{\log X\,\log\log L(X)}{(\log L(X))^2}$$
   的整数 $k$，以及每个非空子集 $A \subseteq S_b(X)$，均有
   $$E_k(A) \ge \frac{|A|^{2k}}{X^{29/225} L(X)^{C+11k}}.$$
   若 $A \subseteq S_b(X) \cap [X, 5X/4]$，分母的对数指数可改进为 $C+10k$。这些界在同一个增长窗口内对所有 $k$ 和所有这样的子集一致成立。

### 核心展开定义（便于独立核对无定义空真）

摘自 [`GoldbachT12/Core.lean`](GoldbachT12/Core.lean)、[`GoldbachT12/Endpoint/Targets.lean`](GoldbachT12/Endpoint/Targets.lean)、[`GoldbachT12/Endpoint/GrowthParameters.lean`](GoldbachT12/Endpoint/GrowthParameters.lean)、[`GoldbachT12/L17_L23_EndpointMain.lean`](GoldbachT12/L17_L23_EndpointMain.lean) 与 [`GoldbachT12/B1/SumEndpointModel.lean`](GoldbachT12/B1/SumEndpointModel.lean)：

```lean
def logScale (X : ℝ) : ℝ := 1 + Real.log (2 * X)

def goldbachRepresentations (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun p ↦ p.Prime ∧ (n - p).Prime)).card

def fewSums (X : ℕ) (b : ℝ) : Finset ℤ :=
  ((Finset.Icc X (2 * X)).filter
    (fun n ↦ Even n ∧ (goldbachRepresentations n : ℝ) ≤ b * (n : ℝ) / (Real.log n) ^ 2)).map natEmbedding

def classicalExceptions (X : ℕ) : Finset ℤ :=
  ((Finset.Icc 4 X).filter (fun n ↦ Even n ∧ goldbachRepresentations n = 0)).map natEmbedding

def sumQuarter (X : ℕ) (b : ℝ) (j : Fin 4) : Finset ℤ :=
  (fewSums X b).filter (fun n ↦ (j.val : ℤ) * X ≤ 4 * (n - X) ∧ 4 * (n - X) ≤ ((j.val : ℤ) + 1) * X)

def additiveEnergy (k : ℕ) (A : Finset ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun pair : (Fin k → A) × (Fin k → A) ↦
    (∑ i, (pair.1 i : ℤ)) = ∑ i, (pair.2 i : ℤ))).card

def growthWindow (X : ℕ) (c : ℝ) (k : ℕ) : Prop :=
  (k : ℝ) ≤ c * Real.log X * Real.log (Real.log (logScale X)) / (Real.log (logScale X)) ^ 2

def energyLower (t C : ℝ) (X k : ℕ) (A : Finset ℤ) : Prop :=
  (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-t) * logScale X ^ (-C) ≤ (additiveEnergy k A : ℝ)

def SumEndpoint (t : ℝ) : Prop :=
  ∃ bsum c C D : ℝ, 0 < bsum ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
    (∀ᶠ X : ℕ in atTop,
      ((fewSums X bsum).card : ℝ) ≤ (X : ℝ) ^ t * logScale X ^ C ∧
      ((classicalExceptions X).card : ℝ) ≤ D * (X : ℝ) ^ t * logScale X ^ C) ∧
    (∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ A : Finset ℤ, A.Nonempty →
      (A ⊆ fewSums X bsum → energyLower t (C + 11 * (k : ℝ)) X k A) ∧
      (A ⊆ sumQuarter X bsum 0 → energyLower t (C + 10 * (k : ℝ)) X k A))
```

---

## 2. 相对上游 `goldbach-frontier` 的增量

本工作（**B1**）在锁定上游 [`goldbach-frontier @ 4824ce79`](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/4824ce79dba1e714a50467412abaca049ce4b352) 提供的 `grh-compact` 零点定理与 DS6 有理证书的基础上，实现了以下推进（技术细节见 [`docs/B1_PLAN.md`](docs/B1_PLAN.md)）：

| 维度 | 上游 `goldbach-frontier` 公开定理 | 本仓库 B1（`endpoint_29_225`） |
| --- | --- | --- |
| 经典例外集 $E(X)$ | $O_\theta(X^\theta)$（要求 $\theta > 29/225$） | $D\,X^{29/225} L(X)^C$（精确端点，无 $\varepsilon$） |
| 少表示集 $S_b(X)$ | 阈值可依赖 $k,\varepsilon$ | 同一固定 $b>0$ 下 $|S_b(X)| \le X^{29/225} L(X)^C$ |
| 加性能量 $E_k(A)$ | 固定 $k$，含 $X^\varepsilon$ 损失 | 同一增长窗口 $k \le c\,\frac{\log X\,\log\log L(X)}{(\log L(X))^2}$ 上一致成立 |
| 对数指数 | 被 $X^\varepsilon$ 吸收 | 全二倍区间 $C+11k$；下四分区间 $C+10k$ |

---

## 3. 形式化验收与公理审计结果

- **工具链锁**：`leanprover/lean4:v4.33.1` · Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
- **上游源码锁**：
  - `2batsloverandomartifactromps-dotcom/goldbach-frontier` @ `4824ce79dba1e714a50467412abaca049ce4b352`
  - `leanprover-community/riemann-hypothesis` @ `40e56bab026552e089d7afcfeff08d2defb9c005`（用于按上游 `MANIFEST.sha256` 还原并校验 481 份 `release-lib` 源文件）
- **Colab Linux 端到端验收（2026-12-05，详录见 [`docs/FORMALIZATION_STATUS.md`](docs/FORMALIZATION_STATUS.md)）**：

| 核验项 | 结果 |
| --- | --- |
| 定向构建 `GoldbachT12.B1.endpoint_29_225` | 通过（12,347 个 Lake 任务） |
| B1 默认 `lake build` | 通过（12,351 个 Lake 任务） |
| 冻结 T12 默认 `lake build` | 通过（3,692 个 Lake 任务） |
| 端点 `#print axioms` | `[propext, Classical.choice, Quot.sound]` |
| 端点传递证明路径审计（[`scripts/AuditEndpointB1.lean`](scripts/AuditEndpointB1.lean)） | 通过，遍历 255,842 个声明，核对实际 `LFunction_eq_zero_re`、`New.grh`、DS6 证书与端点引理来源 |
| B1 全库传递公理审计（[`scripts/AuditB1.lean`](scripts/AuditB1.lean)） | 通过，覆盖 100 个含声明模块、1,164 个声明，公理集限于标准三公理 |
| 源码与冻结校验 | 扫描全部 211 个 `.lean` 源文件，零 `sorry`/`admit`/自定义 `axiom`/`native_decide`；110 个冻结 T12 文件 SHA-256 全吻合 |

---

## 4. 仓库结构与可独立复用模块

```text
.
├── lean-toolchain                  # leanprover/lean4:v4.33.1
├── lakefile.toml                   # 独立 T12 基础库配置（不依赖 goldbach-frontier / grh-compact）
├── lake-manifest.json              # Mathlib 与 8 个上游依赖锁
├── GoldbachT12.lean                # 冻结 T12 根入口
├── GoldbachT12/                    # 基础解析骨架与 T12（3087/25000）条件框架（112 份 .lean）
├── b1/
│   ├── lakefile.toml               # B1 工程配置（引用根目录与锁定 goldbach-frontier）
│   ├── GoldbachB1.lean             # B1 根入口（已导入 B1_Endpoint29_225）
│   └── GoldbachB1/                 # B1 端点实现（97 份 .lean）
├── scripts/
│   ├── setup_b1_upstream.py        # 跨平台拉取锁定上游、校验 release-lib 与可选解压 Linux 缓存
│   ├── verify.sh                   # 一键源码审计、T12 构建、B1 构建与内核审计脚本
│   ├── lakefile-b1-overlay.toml    # 为锁定上游补齐 VendorBridge globs（不修改任何上游 .lean 源码）
│   ├── AuditEndpointB1.lean        # 端点展开类型、255,842 声明传递路径与公理审计
│   ├── AuditB1.lean                # B1 全库 1,164 声明公理审计
│   ├── AuditB1Graph.lean           # B1 传递依赖图公理审计
│   └── frozen-t12.sha256           # 110 份冻结 T12 源文件 SHA-256 清单
└── docs/
    ├── FORMALIZATION_STATUS.md     # 完整形式化状态与分模块审计报告
    ├── B1_PLAN.md                  # B1 端点技术勘察与桥接记录
    └── GITHUB_DISCUSSION_POST.md   # 社区说明贴草稿
```

### 不依赖 DS6 / GRH 证书的可独立复用模块

根目录 `GoldbachT12/` 默认构建**仅依赖 Mathlib**（3,692 任务），适合单独编译或移植：
- `GoldbachT12/L20_ProbSpectrumCover.lean`：几何舍入与概率权大谱的多对数集合谱覆盖与积分转移。
- `GoldbachT12/L15_PrimeSchurClosure.lean`：素数短侧 Fejér–Schur 闭合与混合积分界（含 L23 缩放版）。
- `GoldbachT12/L16_PrimeStopping.lean`：粗数权素数短侧停止分解与截断容斥全圆 $L^2$ 误差。
- `GoldbachT12/L22_ProductTruncation.lean`：Rankin 倾斜、Euler 乘积插值与统一长除子矩。
- `GoldbachT12/Endpoint/` 与 `GoldbachT12/B1/SumEndpointModel.lean`：宽窄 Farey 高度转移、模前缀商权拉回，以及从局部能量推出全二倍区间能量与例外集计数的抽象框架。

---

## 5. 独立复现与核验指南

### 5.1 仅做源码与冻结哈希检查（无需安装 Lean，1 秒完成）

```bash
./scripts/verify.sh --source-only
```

### 5.2 仅编译独立的冻结 T12 基础库（轻量，仅需公开 Mathlib 缓存）

```bash
lake exe cache get
./scripts/verify.sh --t12
```

### 5.3 Linux 下使用预编译缓存快速核验 B1 端点（推荐）

由于上游 DS6 六/七维几何证书模块编译耗时较长且个别模块峰值内存约 11 GiB，我们提供了与 Colab 验收清单 SHA-256 逐项吻合的 Linux 预编译缓存归档：

| 归档文件 | 大小（字节） | SHA-256 | 链接 |
| --- | ---: | --- | --- |
| `B1-and-T12-Linux.tar.gz` | 59,152,414 | `9ea89d587ad95c1d8714fa362dc9d2874bc23cf01b0254ec4e7af954fbe8560d` | [Google Drive](https://drive.google.com/file/d/1M1TC8m9BePyptUDlnvu5xGTKQjU1crtj/view) |
| `B1-compact-GRH-Linux.tar.gz` | 1,199,270,208 | `436dc23427a9d2c015b961308bf866eb647321426e9831c7798f2c98ddf7fe26` | [Google Drive](https://drive.google.com/file/d/1lWO8WmkrP7X1prIyZ0XX5tYBVza8_Z4t/view) |
| `B1-Goldbach-and-support-Linux.tar.gz` | 1,276,936,608 | `e7103870d2c95879fa0e8cc967414f33f82cf4fc8b2f67dd1fc9d91940b60bd2` | [Google Drive](https://drive.google.com/file/d/1TdBR701MgRwXpdEigMbx_VWKoL3_hIs-/view) |

> 完整验收日志与校验记录：[Colab 验收日志](https://drive.google.com/file/d/1bLDQ6VU8XOdIPwDA3qrDhj0FAWmw9Hqz/view) · [源码和完整日志](https://drive.google.com/file/d/1Tk4uS8S8UPVGhrpNe3IvlHQ04o_PXSb-/view) · [SHA-256 清单](https://drive.google.com/file/d/1I5UmxGjKF23d2OHQvoectZItn2VOBkbN/view) · [上游缓存校验记录](https://drive.google.com/file/d/13vHiloSmNbYDG7y-8qGMZfqHFnFpff15/view) · [Google Drive 构建文件夹](https://drive.google.com/drive/folders/1JZkG5xEd2aZNqcpBxILWCQ632ajnepty)

将上述 3 份 `.tar.gz` 放入本地目录（例如 `./cache-downloads/`）后执行：

```bash
python3 scripts/setup_b1_upstream.py --fetch-mathlib-cache --unpack-linux-caches ./cache-downloads
./scripts/verify.sh --audit-only
```

脚本会逐份校验压缩包 SHA-256、恢复 `.olean` 缓存，并直接通过 Lean 4 内核运行 `AuditEndpointB1.lean`、`AuditB1.lean` 与 `AuditB1Graph.lean`。

### 5.4 完全从零源码冷编译 B1（Linux / macOS，建议 ≥16 GiB 内存）

```bash
python3 scripts/setup_b1_upstream.py --fetch-mathlib-cache
./scripts/verify.sh --b1
```

---

## 6. 暂停保留的 T12（$3087/25000 = 0.12348$）路线

`GoldbachT12/` 同时保留了指数为 $t = 3087/25000 = 0.12348$ 的 **T12 条件形式化框架**（零 `sorry`，仅三项标准公理）：
- **已编译通过**：条件端点 `t12_endpoint` / `t12_endpoint_of_archive_intervals`、7 阶段比较核与同序分位收费、35 组 Grundmann–Möller 求积规则（$n=1\ldots 7,\ s=1\ldots 5$）内核矩核验、505 个 Lichtman 型准入列核验、二因子区域 38 格质量核验。
- **尚未闭环**：L08 双频 Kloosterman / Pascadi 固定水平谱方均、L09/L05 解析替换，以及 83,506 行高维归档证书的分格聚合核验（详单见 [`docs/FORMALIZATION_STATUS.md`](docs/FORMALIZATION_STATUS.md)）。

---

## 7. 致谢与上游声明

- 零点定理与 DS6 证书来自锁定提交的 [`goldbach-frontier`](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/4824ce79dba1e714a50467412abaca049ce4b352)（含回移至 Lean `v4.33.1` 的 `grh-compact`）及 [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005)。
- 本仓库采用 Apache License 2.0（见 [`LICENSE`](LICENSE)）。
