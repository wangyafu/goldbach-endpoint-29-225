# GitHub Discussions (`Show and Tell`) 说明贴草稿

> 推荐发帖位置：`https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/new?category=show-and-tell`

---

**建议标题**：
`强哥德巴赫例外集 29/225 精确端点定理与一致增长阶加性能量：Lean 4 端到端零 sorry 核验（含可复用 L15–L22 模块与 T12 0.12348 路线）`

**正文**：

分享一项已完成 Lean 4 端到端内核验收的强哥德巴赫例外集形式化成果：精确指数 $t = 29/225 = 0.12888\ldots$ 的无 $\varepsilon$ 端点定理及一致增长阶加性能量下界。完整源码、审计脚本与状态报告已公开至 [`wangyafu/goldbach-endpoint-29-225`](https://github.com/wangyafu/goldbach-endpoint-29-225)（工具链锁定 `Lean v4.33.1`，基于锁定上游 `goldbach-frontier` 的 `grh-compact` 零点定理与 DS6 有理证书）。

---

## 1. 相对上游与平台基准的精确增量

平台题库中 `L-goldbach-linnik-adjacent-binary-exception-count` 曾引用上游仓库 `2batsloverandomartifactromps-dotcom/goldbach-frontier` 的 `29/225` 外部定理。本工作（代号 **B1**）在锁定提交 [`4824ce79`](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/4824ce79dba1e714a50467412abaca049ce4b352) 提供的 `grh-compact` 零点定理与 DS6 有理证书基础上，将结果推进至**无 $\varepsilon$ 的精确端点与一致增长阶加性能量**：

| 维度 | 上游 `goldbach-frontier` 公开定理 | 本工作 B1（`endpoint_29_225`） |
| --- | --- | --- |
| 经典例外集 $E(X)$ | $O_\theta(X^\theta)$（仅对 $\theta > 29/225$） | $D\,X^{29/225} L(X)^C$（精确端点，无 $\varepsilon$） |
| 少表示集 $S_b(X)$ | 随 $k,\varepsilon$ 浮动的阈值 | 同一固定 $b>0$ 下 $|S_b(X)| \le X^{29/225} L(X)^C$ |
| 加性能量 $E_k(A)$ | 固定整数 $k$，分母含 $X^\varepsilon$，阈值允许依赖 $k,\varepsilon$ | 在增长窗口 $1 \le k \le c\,\frac{\log X\,\log\log L(X)}{(\log L(X))^2}$ 内对所有 $k$ 与非空 $A \subseteq S_b(X)$ 一致成立 |
| 对数指数 | 被 $X^\varepsilon$ 吸收 | 全二倍区间 $[X,2X]$ 为 $C+11k$；下四分区间 $[X,5X/4]$ 为 $C+10k$ |
| GRH 零点输入 | 锁定 `grh-compact` | 直接接入锁定 `Main` 导出的 `LFunction_eq_zero_re`（与主站 `ResearchSupport.GRH` 同源） |

---

## 2. 数学陈述与 Lean 展开定义

令 $R(n)$ 为偶数 $n$ 写成两个素数之和的有序表示数，令 $L(X) = 1 + \log(2X)$。主定理声明为：

```lean
GoldbachT12.B1.endpoint_29_225 : Endpoint.SumEndpoint (29 / 225)
```

命题内容：存在常数 $b, c, C, D > 0$，使得对所有充分大的整数 $X$，以下结论同时成立：

1. **例外集与少表示集精确端点计数**：设 $E(X)$ 为 $[4, X]$ 内满足 $R(n)=0$ 的偶数集，$S_b(X)$ 为 $[X, 2X]$ 内满足 $R(n) \le b n / (\log n)^2$ 的偶数集，则
   $$|E(X)| \le D\,X^{29/225} L(X)^C, \qquad |S_b(X)| \le X^{29/225} L(X)^C.$$
2. **一致增长阶加性能量**：设 $E_k(A)$ 计数 $A$ 中和相等的两组有序 $k$ 元组。对所有满足
   $$1 \le k \le c\,\frac{\log X\,\log\log L(X)}{(\log L(X))^2}$$
   的整数 $k$ 及每个非空子集 $A \subseteq S_b(X)$，均有
   $$E_k(A) \ge \frac{|A|^{2k}}{X^{29/225} L(X)^{C+11k}}.$$
   若 $A \subseteq S_b(X) \cap [X, 5X/4]$，分母对数指数可改进为 $C+10k$。

核心展开定义如下（摘自 `GoldbachT12/Core.lean`、`Endpoint/Targets.lean`、`Endpoint/GrowthParameters.lean`、`L17_L23_EndpointMain.lean`、`B1/SumEndpointModel.lean`）：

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

核心技术改动简述：针对上游 DS6 紧网格在 Type I 墙与双光滑短素数墙处的触界列，构造了共同内移截短与墙带收费预算（控制在原证书严格正余量之内）；建立连续/采样 Farey 转移，替换上游固定 $k$ 的离散网格能量路由；并将一般概率权大谱覆盖（L20）、素数短侧 Fejér–Schur 闭合（L15）、粗数停止分解（L16）与乘积截断统一矩界（L22）装配到同一无参数端点。

---

## 3. 环境锁定、构建与公理审计

- **工具链与上游锁**：
  - `lean-toolchain`：`leanprover/lean4:v4.33.1`
  - Mathlib：`0df444a360eaa60ab8c11dca51a86af692955474`
  - 上游 `goldbach-frontier`：`4824ce79dba1e714a50467412abaca049ce4b352`
- **Colab Linux 端到端验收记录（2026-12-05）**：

| 核验项 | 实测结果 |
| --- | --- |
| 定向构建 `GoldbachT12.B1.endpoint_29_225` | 通过（12,347 个 Lake 任务） |
| B1 默认 `lake build` | 通过（12,351 个 Lake 任务） |
| 冻结 T12 默认 `lake build` | 通过（3,692 个 Lake 任务） |
| `#print axioms GoldbachT12.B1.endpoint_29_225` | `[propext, Classical.choice, Quot.sound]` |
| 端点传递证明路径审计 | 两次通过，共遍历 255,842 个声明，核对实际 GRH、DS6 证书与端点引理来源 |
| B1 全库传递公理审计 | 通过，覆盖 100 个含声明模块、1,164 个声明，公理集限于三项标准公理 |
| 源码与冻结校验 | 扫描 211 个源文件，零 `sorry` / `admit` / 自定义 `axiom` / `native_decide`；冻结 110 个文件 SHA-256 全吻合 |

全部 3,684 个项目模块产物构成为：B1（98）、紧凑 GRH（795）、上游 Goldbach/DS6（2,118）、发布库（481）、上游桥接（73）、PNT（6）、T12（113）。

---

## 4. 不依赖 DS6 / GRH 证书的可独立复用模块

B1 的上游 DS6 证书体量较大（个别模块编译峰值内存约 11 GiB），但本工程基础层 `GoldbachT12/` 中的默认构建**完全不引入 `goldbach-frontier` 或 `grh-compact`**（仅依赖 Mathlib，3,692 任务），以下模块接口干净，较易评估向平台 `Lean v4.36.0` 移植复用：

- **`L20_ProbSpectrumCover`**：几何舍入与概率权大谱由多对数个集合大谱覆盖，含增长阶版本及保幂节省积分转移。
- **`L15_PrimeSchurClosure`**：素数短侧 Fejér–Schur 闭合（高行步窗积分与 $O(X/L)$ 混合积分界，含 L23 缩放版）。
- **`L16_PrimeStopping`**：约数矩、第一停止素因子拆分、分组矩形、离散 Fourier 展开与截断容斥的全圆 $L^2$ 误差。
- **`L22_ProductTruncation`**：Rankin 倾斜、Euler 乘积插值与统一长除子矩，支持将能量阶数推进至 $\frac{\log X\,\log\log L(X)}{(\log L(X))^2}$ 窗口。
- **`Endpoint.FareyTransfer` / `PrefixTransfer` / `PrefixPullback` / `Covering` / `SumEndpointModel`**：宽窄 Farey 高度转移、模前缀商权谱拉回，以及由下四分局部能量统一推出全二倍区间能量、少表示计数与经典例外集计数的抽象框架。

---

## 5. 延伸路线：暂停保留的 T12（$3087/25000 = 0.12348$）现状

在原路线中，我们已完成了指数为 $t = 3087/25000 = 0.12348$ 的 **T12 条件形式化框架**（零 `sorry`，标准三公理）：
- **已编译通过**：条件主定理 `t12_endpoint` / `t12_endpoint_of_archive_intervals`（涵盖少表示和、少表示差、经典例外集与增长阶能量）、7 阶段比较核与同序分位收费、35 组 Grundmann–Möller 求积规则（$n=1\ldots 7,\ s=1\ldots 5$）内核矩核验、505 个 Lichtman 型准入列核验，以及二因子区域 38 格质量核验。
- **尚未闭环的缺口**（仍以显式解析接口或待补证书形式保留）：
  1. **L08**：固定水平谱方均与双频 Kloosterman 平均（`SpectralInputs.pascadiTwoFrequency`）；
  2. **L09 / L05**：双光滑固定盒谱节省与 Lichtman–Drappeau（`arXiv:2309.08522v1`）定理 1.8 的形式化代入；
  3. **高维归档证书核验**：83,506 行归档的类型标签、高维阈值切割单形覆盖与整数权聚合。

---

## 6. 复核材料索引与开放讨论

- **源码仓库与状态报告**：[`wangyafu/goldbach-endpoint-29-225`](https://github.com/wangyafu/goldbach-endpoint-29-225) · [完整形式化状态报告](https://github.com/wangyafu/goldbach-endpoint-29-225/blob/main/docs/FORMALIZATION_STATUS.md) · [B1 技术勘察与桥接记录](https://github.com/wangyafu/goldbach-endpoint-29-225/blob/main/docs/B1_PLAN.md)
- **Colab 验收与 Linux 预编译复核包**（Google Drive，均附 SHA-256 校验，可用仓库内 `scripts/setup_b1_upstream.py --unpack-linux-caches` + `scripts/verify.sh --audit-only` 一键校验）：
  - [Colab 验收日志](https://drive.google.com/file/d/1bLDQ6VU8XOdIPwDA3qrDhj0FAWmw9Hqz/view) · [源码和完整日志](https://drive.google.com/file/d/1Tk4uS8S8UPVGhrpNe3IvlHQ04o_PXSb-/view)
  - [B1 与 T12 项目产物](https://drive.google.com/file/d/1M1TC8m9BePyptUDlnvu5xGTKQjU1crtj/view) · [SHA-256 清单](https://drive.google.com/file/d/1I5UmxGjKF23d2OHQvoectZItn2VOBkbN/view) · [构建文件夹](https://drive.google.com/drive/folders/1JZkG5xEd2aZNqcpBxILWCQ632ajnepty)
  - [紧凑 GRH 缓存](https://drive.google.com/file/d/1lWO8WmkrP7X1prIyZ0XX5tYBVza8_Z4t/view) · [Goldbach 支撑依赖缓存](https://drive.google.com/file/d/1TdBR701MgRwXpdEigMbx_VWKoL3_hIs-/view) · [上游缓存校验记录](https://drive.google.com/file/d/13vHiloSmNbYDG7y-8qGMZfqHFnFpff15/view)

**欢迎维护者与社区同行指正和讨论**：
1. 欢迎对 `Endpoint.SumEndpoint (29 / 225)` 的定义展开、公理闭包与上游接线做独立复核；
2. 评估 `L15 / L16 / L20 / L22` 及 Farey/前缀转移模块向平台 `Lean v4.36.0` 移植作为公共工具的价值；
3. 如社区对推进 **T12（$3087/25000 = 0.12348$）** 有兴趣，可进一步讨论将 L08 / L09 / L05 或高维分格核验整理为 `v4.36.0` 下的独立路线提案（Roadmap PR）。
