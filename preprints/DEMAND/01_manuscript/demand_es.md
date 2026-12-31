# Cotas óptimas de demanda para descomposiciones fraccionales en triángulos de complejos simpliciales densos

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
[ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Artículo D · Preprint 1.0 · 31 de diciembre de 2026**  
DOI: <https://doi.org/10.5281/zenodo.25852581>  
[Serie](https://github.com/jtraverso/dense-triangle-decompositions) · [Suplemento en Lean](https://github.com/jtraverso/dense-triangle-decompositions/tree/paper-d-v1.0/preprints/DEMAND/05_formalization)

## Resumen

Los artículos A y B de esta serie estudian la existencia y el número de descomposiciones enteras en triángulos. El artículo C determina el umbral de codegrado para los sistemas de ternas de Steiner. Estudiamos cuánto pueden variar, de manera independiente, las demandas de las aristas en una descomposición fraccional. Sea $G$ un grafo de orden $n$ y grado mínimo al menos $(1-x)n$. Supongamos que por cada arista pasan a lo sumo $yn$ triángulos prohibidos de $G$. Buscamos pesos no negativos en los triángulos permitidos cuya suma en cada arista sea igual a su demanda. Escribimos $\sigma=1-4x-3y$. Para $\sigma>0$ demostramos que toda elección de demandas en $[1-\sigma/3,1+\sigma/3]$ es factible. El coeficiente $1/3$ es el mejor posible para el conjunto de todas las holguras positivas. Cuando $\sigma$ tiende a cero, el mayor radio válido universalmente es $(1/2+o(1))\sigma$. Las dos constantes provienen de cortes distintos. Para el segundo resultado conservamos un resto de cuarto orden en el criterio local de Liu, recuperamos tres clases de tamaños casi iguales a partir de un vector de precios duales y estimamos el costo de los vértices excepcionales. Para una holgura positiva fija damos también un desarrollo cuadrático de la variación de la entropía máxima cuando los triángulos prescritos cubren $o(n)$ aristas en cada vértice.

Clasificación MSC 2020: 05C70, 05C35, 05B07. Palabras clave: descomposiciones fraccionales en triángulos, demandas de aristas, complejos simpliciales, estabilidad, entropía máxima.

## 1. Demandas de las aristas

Un triángulo que intersecta ambos lados de un corte usa dos aristas del corte y una interna. Por tanto, la demanda total del corte no puede superar el doble de la demanda interna. En un grafo completo, un corte equilibrado admite un aumento de aproximadamente un tercio en las demandas del corte si disminuimos las internas en la misma cantidad. En un grafo cuatripartito completo con partes iguales, agrupar las partes de dos en dos da la igualdad para demandas unitarias. Añadir un emparejamiento en cada parte deja un pequeño margen. Estos dos cortes dan las constantes óptimas en extremos opuestos del intervalo de densidades.

Sea $G=(V,E)$ un grafo simple de $n\ge 1$ vértices. Fijamos una familia $\mathcal F$ de triángulos de $G$, a los que llamamos *caras*. Para $ij\in E$ escribimos
$$
 D_i=|N(i)|,\qquad L_{ij}=\{z:ijz\in\mathcal F\},\qquad q_{ij}=|L_{ij}|.
$$
Nuestras hipótesis, para $x,y\ge0$, son
$$
 D_i\ge(1-x)n,\qquad
 |(N(i)\cap N(j))\setminus L_{ij}|\le yn,\qquad
 4x+3y+\sigma\le1. \tag{1}
$$
La primera cota cuenta a $i$ entre sus propios no vecinos. La segunda solo cuenta las caras ausentes cuyas tres aristas están presentes. Una demanda $b\in\mathbb R^E$ es *factible* si existen pesos $w_T\ge0$ tales que
$$
 \sum_{T\in\mathcal F:\,e\subset T} w_T=b_e\qquad(e\in E).
$$
Para $0<\sigma<1$ sea $R^*(\sigma)$ el supremo de los radios $r\ge0$ para los cuales toda demanda con $\|b-\mathbf1\|_\infty\le r$ es factible en todo complejo finito para el que existen $x,y\ge0$ que satisfacen (1). Las perturbaciones en aristas distintas pueden tener signos opuestos. El par $(x,y)$ puede depender del complejo.

**Teorema 1.1 (todas las holguras positivas).** Para $0<\sigma<1$ se cumplen las siguientes cotas. La caja cerrada que determina la cota inferior es factible en su totalidad para todo orden.
$$
 \max\{\sigma/3,r_0(\sigma)\}\le R^*(\sigma)\le 1/3,\qquad
 r_0(\sigma)=\frac{174\sigma}{500+201\sigma}.
$$
El segundo término del máximo es mayor para $0<\sigma<22/201$ y los dos términos coinciden en $22/201$. El coeficiente lineal común óptimo satisface
$$
 \inf_{0<\sigma<1}\frac{R^*(\sigma)}{\sigma}
 =\lim_{\sigma\uparrow1}\frac{R^*(\sigma)}{\sigma}=\frac13.
$$

La caja también permite controlar el maximizador de la entropía. Si perturbamos ligeramente cada demanda en la dirección del potencial de su arista, el producto dual cambia en un múltiplo de la suma de los valores absolutos de los potenciales. Los pesos factibles para las dos perturbaciones opuestas acotan esa suma. La Proposición 8.1 convierte esta estimación media en una cota para cada potencial en toda la región estricta de densidad, para demandas en una caja fija más pequeña de radio $\rho<r_0(\sigma)$.

**Teorema 1.2 (holgura pequeña).** Se cumple
$$
 \lim_{\sigma\downarrow0}\frac{R^*(\sigma)}{\sigma}=\frac12.
$$

El Teorema 1.2 es uniforme en $n$. Para cada $0<c<1/2$, un mismo $\sigma_0(c)>0$ sirve para todo orden y todo reparto de la deficiencia entre aristas y caras. Para $0<\sigma\le\sigma_0(c)$, la caja cerrada de radio $c\sigma$ es factible en su totalidad. Damos una elección suficiente de $\sigma_0(c)$ que se obtiene de la demostración finita del suplemento (véase [Formalización](#formalización)). Para estimaciones numéricas con una holgura dada suele ser más útil el Teorema 1.1. Estos dos límites dejan abierta la dependencia exacta respecto de $\sigma$ en el interior.

### 1.1. Relación con trabajos anteriores

Para demandas unitarias, Delcourt, Lesgourgues y Postle [1, Teorema 1.4] demostraron la existencia de una descomposición fraccional para órdenes suficientemente grandes en la región $x/0.21+y/0.27\le 1$. En la Sección 5.1 propusieron la región más amplia $4x+3y\le1$. En el esqueleto completo, la construcción tripartita de Lee [4], en la forma de [1, Proposición 4.2], da la cota inferior $2/3$ para el umbral fraccional de los sistemas de ternas de Steiner. Liu [2] demostró un criterio local para demandas unitarias que, por inclusión y exclusión, da la factibilidad en toda la región $4x+3y\le1$. Usamos su optimización sobre las aristas y su desigualdad escalar. La formulación con tres copias de la prueba formal sigue el enfoque tripartito de Liu [3]. En el Lema 2.1 mantenemos las demandas $b_e$ en las sumas por vértice. Conservamos además la capacidad no utilizada de las aristas y el exceso de las caras en (6), que nos permitirán estudiar los casos próximos a la igualdad. El Corolario 2.2 recoge las consecuencias para demandas unitarias, entre ellas el umbral fraccional $2/3$. Liu [2, versión 1.3.0] estudia también por qué no se alcanza el ínfimo en el extremo y da cotas para órdenes finitos.

Este es el artículo D de la serie sobre descomposiciones en triángulos y enumeración combinatoria. En la región estricta $x/(137/637)+y/(137/500)<1$, con holgura fija y orden suficientemente grande, el artículo A [6] caracteriza la existencia de una descomposición entera por la pertenencia al retículo de triángulos y acota por dos su índice en el retículo de divisibilidad. El artículo B [7] cuenta las descomposiciones en esa región en función de la entropía fraccional máxima. El artículo C [8] trata el problema entero en el grafo completo y demuestra el umbral exacto de codegrado $\lfloor3n/4\rfloor-1$ para todo orden suficientemente grande $n\equiv1,3\pmod6$. En la Sección 8 volvemos al maximizador de la entropía del artículo B. Calculamos la variación del óptimo fraccional al prescribir un empaquetamiento. Estimar la variación correspondiente del número de descomposiciones enteras es un problema aparte.

### 1.2. Precios y los dos cortes

Un *precio* es una función $\phi:E\to\mathbb R$ que satisface $\phi(T):=\sum_{e\subset T}\phi_e\ge0$ en cada cara. Llamamos rojas a las aristas negativas y azules a las demás. Escribimos
$$
 P=\sum_{e\ \mathrm{red}}|\phi_e|,\quad B=\sum_{e\ \mathrm{blue}}\phi_e,\quad
 \Delta=B-P,\quad W=B+P.
$$
Salvo que especifiquemos un orden, contamos cada arista una sola vez. Por dualidad de conos en dimensión finita, $b$ es factible si y solo si $\sum_e b_e\phi_e\ge0$ para todo precio. Para $\phi$ fijo, el mínimo sobre la caja es $\Delta-rW$ y se alcanza al aumentar las demandas rojas y disminuir las azules. Así, la caja es factible si y solo si
$$
 \Delta\ge rW\qquad\text{para todo precio.} \tag{2}
$$

Para un corte tomamos $\phi=-1$ en las aristas del corte y $\phi=2$ en las internas de cada lado. El precio de un triángulo es cero o seis. En $K_{2m}$, con todas las caras permitidas, el corte equilibrado exige por tanto
$$
 m^2(1+r)\le 2m(m-1)(1-r).
$$
Al tomar $2/m\le1-\sigma$ se cumple (1) con $x=1/(2m)$ y $y=0$. Obtenemos $r\le(m-2)/(3m-2)<1/3$.

Para el segundo corte tomamos cuatro partes de tamaño $2m$, todas las aristas entre partes y un emparejamiento perfecto en cada parte. De nuevo permitimos todos los triángulos. Cada vértice tiene grado $6m+1$, de modo que la holgura es $1/(2m)$. Agrupamos las partes de dos en dos. Cada vértice tiene $4m$ aristas del corte y $2m+1$ internas. Por tanto,
$$
 4m(1+r)\le2(2m+1)(1-r),\qquad r\le\frac1{4m+1}.
$$
Con $m=\lfloor1/(2\sigma)\rfloor$ se obtiene $R^*(\sigma)\le\sigma/(2-3\sigma)$ para $0<\sigma\le1/2$. Al dividir por $\sigma$ y hacer $\sigma\downarrow0$ obtenemos $\limsup_{\sigma\downarrow0}R^*(\sigma)/\sigma\le1/2$, la cota superior del Teorema 1.2.

Las cotas inferiores tienen demostraciones distintas. Para el Teorema 1.1 aumentamos la demanda de las aristas rojas, limitamos el aumento en cada vértice y compensamos la pérdida resultante con un segundo recuento de caras. Para el Teorema 1.2 estudiamos un precio próximo a la igualdad en (2). Sus aristas negativas tendrían que aproximarse a un grafo tripartito completo equilibrado. Estimamos entonces la contribución de cada vértice excepcional según las caras que puede aportar a las tres clases grandes.

## 2. La desigualdad local y su resto

Sean $q=1-2x-y$ y $d_i=D_i-(1-x)n$. Por inclusión y exclusión,
$$
 q_{ij}\ge D_i+D_j-(1+y)n\ge qn+d_i+d_j,\qquad
 3q_{ij}\ge2D_i+\sigma n+d_i+3d_j. \tag{3}
$$
En particular, $q\ge(1+\sigma)/2$.

**Lema 2.1 (desigualdad local ponderada).** Supongamos que $b_e\ge1$ en cada arista y que $2\sum_{e\ni i}b_e\le3q_{ij}$ en ambos extremos de cada arista $ij$. Entonces $b$ es factible.

*Demostración.* Fijamos un precio con $P>0$. Siguiendo a Liu [2], elegimos $X_e\ge0$ de modo que maximice
$$
 -\sum_e\phi_e X_e-\frac14\sum_i a_i^4,\qquad a_i=\sum_{e\ni i}X_e .
$$
El término cuártico domina en el infinito. Un peso positivo pequeño sobre una arista roja da un valor positivo. La derivada lateral en cada coordenada da
$$
 l_i=a_i^3,\qquad s_{ij}=l_i+l_j+\phi_{ij}\ge0,\qquad X_{ij}s_{ij}=0.
$$
Llamamos *activa* a $ij$ si $X_{ij}>0$. Toda arista activa es roja. Definimos
$$
 m_{ij}=X_{ij}(a_i^2+a_j^2),\qquad
 Y=\sum_{ij\in E}m_{ij}=\sum_i l_i>0.
$$
Para una cara $T$ ponemos $H_T=\sum_{i\in T}l_i$ y
$$
 \omega_T=\frac{3\sum_{e\subset T}m_e}{4H_T},\qquad
 \Omega_e=\sum_{T\supset e}\omega_T ,
$$
donde tomamos $\omega_T=0$ si $H_T=0$.

Solo necesitamos $\Omega_{iz}\le1$ cuando $s_{iz}>0$. En ese caso $X_{iz}=0$. La contribución en $iz$ a través de una arista activa $ij$ es
$$
 X_{ij}\,\frac{3(a^2+b^2)}{4(a^3+b^3+c^3)},\qquad
 (a,b,c)=(a_i,a_j,a_z).
$$
Cuando $a+c>0$, elegimos $\alpha,\beta>0$ mediante
$$
 \alpha^3+3a^2\alpha=2(a^3+c^3)=\beta^3+3c^2\beta.
$$
El coeficiente de $X_{ij}$, restado de $1/(2\alpha)$, da exactamente
$$
 \frac{(b-\alpha)^2(2b+\alpha)}{4\alpha(a^3+b^3+c^3)}. \tag{4}
$$
La suma de las contribuciones a través de $i$ es entonces a lo sumo $a/(2\alpha)$. La cota análoga a través de $z$ es $c/(2\beta)$. Si $a=c=0$, ambas contribuciones se anulan.

Escribimos $p=a/\alpha$, $p'=c/\beta$ y $F(t)=2t^3/(1+3t^2)$. Entonces $F(p)+F(p')=1$. Ambos argumentos pertenecen a $[0,2]$ porque $F$ es creciente y $F(2)>1$. Por sustracción directa,
$$
 F(2-p)-F(p')=\frac{3(p-1)^4}{(1+3p^2)(1+3(2-p)^2)}.
$$
En este intervalo el denominador es $16-12(p-1)^2+9(p-1)^4\le16$ y $0\le F'\le1$. Por tanto,
$$
 2-p-p'\ge\frac3{16}(p-1)^4,\qquad \Omega_{iz}\le(p+p')/2\le1. \tag{5}
$$
Finalmente, $\sum_{e\subset T}s_e=2H_T+\phi(T)$. Al sumar primero sobre las aristas y luego sobre las caras obtenemos
$$
 \begin{aligned}
 \sum_e b_e s_e
 &\ge\sum_e\Omega_e s_e
 \ge\frac32\sum_{ij}q_{ij}m_{ij}\\
 &\ge\sum_{ij}X_{ij}\left(a_i^2\sum_{e\ni i}b_e+
                                 a_j^2\sum_{e\ni j}b_e\right)
 =\sum_i l_i\sum_{e\ni i}b_e .
 \end{aligned}
$$
La diferencia entre los términos extremos es $\sum_e b_e\phi_e$. Esto demuestra el lema por dualidad. $\square$

**Corolario 2.2.** Las demandas unitarias son factibles bajo (1) con $\sigma=0$. El umbral fraccional de los sistemas de ternas de Steiner, con la convención de límite por la derecha de [1], es $2/3$.

*Demostración.* Para la primera afirmación basta (3). Para la segunda consideramos la sombra efectiva, cuyas aristas son precisamente los pares que pertenecen al menos a una cara. Si su grado mínimo es al menos $(1-\varepsilon)(n-1)$ y cada uno de esos pares pertenece al menos a $(2/3+\eta)(n-2)$ caras, entonces $3q_{ij}\ge 2(n-1)$ para $n$ suficientemente grande con $\eta>0$ fijo. Se aplica el Lema 2.1 incluso antes de hacer que $\varepsilon$ decrezca a cero. Los ejemplos de Lee [4] con sombra completa en la forma de [1, Proposición 4.2] dan la cota inversa. $\square$

Para usar el cálculo más adelante, fijamos $b_e=1$ y conservamos los términos no negativos. Por (3),
$$
 \Delta\ \ge\ \sum_e(1-\Omega_e)s_e+\sum_T\omega_T\phi(T)
       +\frac{\sigma nY}{2}+\frac12\sum_i l_i d_i . \tag{6}
$$
El primer término mide la parte de la capacidad de la arista que quedó sin utilizar en (4) y (5). El segundo se anula en las caras de precio total cero.

## 3. Demanda en una estrella roja

En lo que resta de la demostración de los Teoremas 1.1 y 1.2 aumentamos $y$, si hace falta, para que $4x+3y+\sigma=1$. Escribimos
$$
 A=1+y,\qquad D=x+y,\qquad \tau_0=A/2,\qquad
 q=A-2D=(1+\sigma+y)/2 .
$$
Sea $R_i$ el grado rojo de $i$ y sea $r_i=R_i/n$. Cada vecino rojo común de los extremos de una arista roja da un triángulo prohibido. Se sigue que
$$
 r_i+r_j\le A\qquad(ij\text{ roja}). \tag{7}
$$

**Lema 3.1.** Para $t\ge \tau_0$ definimos la pérdida en una arista roja y la pérdida total mediante
$$
 \ell_{ij}=\left(1-\frac{t}{\max(r_i,r_j)}\right)_+,\qquad
 \mathcal L=\sum_{ij\ \mathrm{red}}|\phi_{ij}|\ell_{ij}.
$$
Entonces $\Delta\ge \sigma(P-\mathcal L)/(2t)$. Si $0\le\eta<1$ y
$$
 (1-r)(r-t)\le\eta r(r-D)\qquad(t<r\le1), \tag{8}
$$
la caja de radio $\sigma(1-\eta)/(4t+\sigma(1+\eta))$ es factible.

*Demostración.* Ponemos $g_{ij}=1-\ell_{ij}$ en las aristas rojas y cero en las demás. En $i$ con $r_i\le t$, la suma de $g$ es a lo sumo $tn$. Cuando $r_i>t$, todos los vecinos rojos tienen grado rojo menor que $tn$ por (7), de modo que cada término vale $t/r_i$. Así, por (3), $b_e=1+\sigma g_e/(2t)$ satisface las hipótesis del Lema 2.1. Su producto escalar con $\phi$ demuestra la primera afirmación.

Sean $U=\{i:r_i>t\}$ y $P_i$ la masa roja en $i$. Ninguna arista roja tiene ambos extremos en $U$. Para cada arista roja $ij$ incidente en $i\in U$, al menos $(r_i-D)n$ vecinos rojos $v$ de $i$ dan una cara $ijv$. Cada arista azul $jv$ así obtenida aporta al menos $|\phi_{ij}|+|\phi_{iv}|$. Al sumar sobre los pares no ordenados de vecinos rojos obtenemos
$$
 (r_i-D)nP_i\le B.
$$
Además, $|U|\le(1-r_i)n$, pues $U$ no intersecta la vecindad roja de $i$. Por (8),
$$
 |U|(1-t/r_i)P_i\le\eta B .
$$
Cada arista roja con pérdida positiva tiene exactamente un extremo en $U$. Por tanto, para $U\ne\varnothing$, al promediar sobre $i\in U$ obtenemos
$$
 \mathcal L=\sum_{i\in U}(1-t/r_i)P_i\le\eta B.
$$
Si $U=\varnothing$, entonces $\mathcal L=0$. Ahora bien, $2t(B-P)\ge\sigma(P-\eta B)$. Al sustituir $2B=W+\Delta$ y $2P=W-\Delta$ obtenemos el radio del enunciado. $\square$

Nos servirán dos elecciones. Con $t=2/3$ y $D\le1/3$ podemos tomar $\eta=9/125$. En efecto, al multiplicar por 375, la diferencia requerida es $402r^2-634r+250$, cuyo mínimo es positivo. Obtenemos así el radio auxiliar
$$
 r_0(\sigma)=\frac{174\sigma}{500+201\sigma}. \tag{9}
$$
Esto demuestra la parte del Teorema 1.1 correspondiente a $r_0$. De hecho,
$$
 r_0(\sigma)-\sigma/3=\frac{\sigma(22-201\sigma)}{3(500+201\sigma)}.
$$
Usaremos el interior de esta caja en la Sección 8.

**Lema 3.2.** Si $0<\sigma\le53/250$, la caja de radio $\sigma/3$ es factible.

*Demostración.* Usamos $t=\tau_0$ y $\eta=(1-2y-\sigma)/(3+\sigma)$. El numerador es $4x+y$. El radio del Lema 3.1 es ahora $\sigma/3$. Para demostrar (8) ponemos $J=3+\sigma$ y $g=1-2y-\sigma$. El coeficiente principal de la cuadrática en $r$ es positivo, por lo que basta que
$$
 4\tau_0(J+g)J-\big((1+\tau_0)J+gD\big)^2\ge0.
$$
Al escribir $b=4x$ y $s=\sigma$, el lado izquierdo multiplicado por 1296 es
$$
 \begin{aligned}
 &704-2720s-2724s^2-440s^3-4s^4\\
 &\quad+b(2320+1500s-312s^2-52s^3)
 -b^2(1113+726s+177s^2)\\
 &\quad-b^3(44+52s)-4b^4 .
 \end{aligned}
$$
La primera línea es positiva en $s=53/250$ y decrece hasta ese punto. Si sustituimos $b^2,b^3,b^4$ por $b$ en los términos negativos y omitimos $1500sb$, el coeficiente de $b$ sigue siendo positivo incluso en $s=53/250$. $\square$

## 4. Recuento de caras en los dos extremos de una arista roja

Demostramos ahora el Teorema 1.1 para $1/5\le\sigma<1$. Junto con el Lema 3.2 esto cubre todo el intervalo. La estimación $\mathcal L\le\eta B$ compara cada estrella grande con la masa azul total. En este intervalo necesitamos saber qué aristas azules compensan la pérdida de una arista roja dada.

En el Lema 3.1 usamos $t=\tau_0$ y ponemos
$$
 H_\sigma=\frac{3+\sigma}{3-\sigma},\qquad
 \lambda=1-\frac{2A}{3-\sigma}=\frac{4x+y}{3-\sigma}.
$$
Si (2) fallara en $r=\sigma/3$ tendríamos $B<H_\sigma P$. Como $\Delta\ge\sigma(P-\mathcal L)/A$, también se seguiría que
$$
 \mathcal L>\lambda P. \tag{10}
$$

### 4.1. Segunda aplicación de las desigualdades de las caras

A una cara con una sola arista roja $ij$ le asignamos el coeficiente $1/(2nv)$, donde $u=r_i\le v=r_j$. Si la cara tiene dos aristas rojas y una arista azul $ab$, usamos el coeficiente $(1/r_a+1/r_b)/(2n)$. El coeficiente de una cara sin aristas rojas es cero.

Una arista azul $ab$ aporta a lo sumo $1/(2nr_a)$ a través de $a$ por cada vecino rojo de $a$ que completa una cara. Si $r_a=0$, no hay tal contribución. El total a través de $a$ es a lo sumo $1/2$ y lo mismo vale a través de $b$. Al multiplicar $\phi(T)\ge0$ por los coeficientes de las caras y sumar, obtenemos
$$
 B\ge\sum_{ij\ \mathrm{red}}|\phi_{ij}|F_{ij},
$$
donde $F_{ij}$ es la suma de los coeficientes en $ij$.

Fijamos $ij$ como antes. Entre los vértices de $L_{ij}$, hay $Un$ vecinos rojos de $i$ y $Vn$ vecinos rojos de $j$. Los conjuntos son disjuntos. Denotamos por $S$ su unión y escribimos $M=U+V$. En cada lado perdemos a lo sumo $xn$ no vecinos del otro extremo y $yn$ caras ausentes. Así, $U\ge(u-D)_+$ y $V\ge(v-D)_+$. Al separar las caras con una y con dos aristas rojas obtenemos
$$
 \begin{aligned}
 2F_{ij}
 &=\frac{q_{ij}/n-U-V}{v}+\frac Uv+\frac Vu+\frac1n\sum_{k\in S}\frac1{r_k}\\
 &=\frac{q_{ij}}{nv}+V\left(\frac1u-\frac1v\right)+\frac1n\sum_{k\in S}\frac1{r_k}.
 \end{aligned} \tag{11}
$$

**Lema 4.1.** La unión de los dos conjuntos satisface
$$
 \frac1n\sum_{k\in S}\frac1{r_k}\ge\frac{(1+\sqrt{M+y})^2}{A}-2 .
$$

*Demostración.* Si se cumple $r_k\le A/2$ en todo $S$, basta la cota inferior $2M/A$, pues la diferencia multiplicada por $A$ es $(1-\sqrt{M+y})^2$. En caso contrario, sea $\xi>A/2$ el máximo en $S$. Un vértice que lo alcanza tiene al menos $(M+\xi-1)n$ vecinos rojos en $S$. Cada uno tiene grado rojo a lo sumo $(A-\xi)n$ por (7). Como $1/(A-\xi)>1/\xi$, incluso una cota inferior negativa para su número da
$$
 \frac1n\sum_{k\in S}\frac1{r_k}
 \ge\frac{M+\xi-1}{A-\xi}+\frac{1-\xi}{\xi}
 =\frac{M+y}{A-\xi}+\frac1\xi-2 .
$$
La desigualdad de Cauchy da el resultado. $\square$

### 4.2. Compensación de la pérdida

Afirmamos que
$$
 F_{ij}\ge H_\sigma+k(\ell_{ij}-\lambda), \tag{12}
$$
donde $k$ toma los valores $1$, $4/5$ o $0$ en los sucesivos intervalos de la Tabla 1. Al sumar con los precios efectivos, esta cota compensa la pérdida de (10).

Ponemos $a=\max(u,D)$, $b=\max(v,D)$ y $z=\sqrt{a+b-2D+y}$. Entonces $y\le z^2\le M+y$ y $z^2\le1$. Para la última cota usamos (7) si $u\ge D$, la identidad $z^2=v-x$ si $u<D\le v$ y $z^2=y$ en los demás casos. Por (11) y el Lema 4.1,
$$
 \begin{aligned}
 2F_{ij}
 &\ge\frac qb+(b-D)\left(\frac1a-\frac1b\right)+\frac{(1+z)^2}A-2\\
 &=\frac{1-x}{b}+\frac{z^2+x}{a}+\frac{(1+z)^2}A-4 .
 \end{aligned} \tag{13}
$$
En efecto, si $v<D$, el segundo término de la primera línea se anula. En caso contrario, $b=v$ y al sustituir $u$ por $a$ la diferencia no negativa de recíprocos solo puede disminuir. La igualdad usa $q+D=1-x$ y $a+b-D=z^2+x$.

Cuando $z\le1/5$, se cumple $v\le z^2+D\le1/25+4/15<1/2$, de modo que $\ell_{ij}=0$. Ahora bien, $q\ge(1+\sigma)/2$ y $D=(1-\sigma+y)/4\le(1-\sigma+z^2)/4$. En particular, $v\le(1-\sigma+5z^2)/4$. Por (11),
$$
 2F_{ij}\ge q/v\ge\frac{2(1+\sigma)}{1-\sigma+5z^2}\ge2H_\sigma .
$$
La última comparación se reduce a $4\sigma\ge(15+5\sigma)z^2$, que se deduce de $z^2\le1/25$ y $\sigma\ge1/5$.

Para $1/5\le z\le1$, la pérdida es el máximo entre cero y $1-A/(2b)$. Para cada $j=0,1$ definimos
$$
 f=1-x+jkA,\qquad g=z^2+x,\qquad K=4+2H_\sigma+2k(j-\lambda).
$$
Al pasar el término recíproco de la pérdida al lado izquierdo de (13) obtenemos $f/b+g/a$. Por la desigualdad de Cauchy y $a+b=z^2+2x+y$, basta entonces verificar
$$
 \frac{(\sqrt f+\sqrt g)^2}{z^2+2x+y}+\frac{(1+z)^2}A\ge K . \tag{14}
$$

### 4.3. Un certificado racional

Detallamos una verificación finita de (14). Con $J=(3-\sigma)A$ ponemos
$$
 H=J\left[(z^2+2x+y)\left(K-\frac{(1+z)^2}A\right)-f-g\right],
 \qquad G=4J^2fg-H^2 .
$$
Como $J>0$, basta que se cumpla $H\le0$ o $G\ge0$. Sustituimos $x=(1-\sigma)t/4$ y $y=(1-\sigma)(1-t)/3$. En cada fila de la Tabla 1, la caja inicial es el producto del intervalo indicado para $\sigma$ por $[0,1]$ para $t$ y por $[1/5,1]$ para $z$.

El grado en $t$ depende de $k$. Para verlo, eliminamos los denominadores antes de desarrollar. Con $B_0=3-\sigma$ obtenemos
$$
 \begin{aligned}
 N&=B_0 K=4B_0+2(3+\sigma)+2k(jB_0-4x-y),\\
 H&=(z^2+2x+y)\big(AN-B_0(1+z)^2\big)-B_0 A(f+g).
 \end{aligned}
$$
Solo $(z^2+2x+y)AN$ aporta un término cúbico. Los tres coeficientes lineales son $(1-\sigma)/6$, $-(1-\sigma)/3$ y $-4k(1-\sigma)/3$. Como $4J^2fg$ tiene grado a lo sumo cuatro en $t$, obtenemos
$$
 [t^3]H=\frac{2k(1-\sigma)^3}{27},\qquad
 [t^6]G=-\frac{4k^2(1-\sigma)^6}{729}.
$$

Tabla 1. Bisecciones que certifican (14). Las dos últimas columnas cuentan las hojas y los coeficientes racionales.

| $\sigma$ | $k$ | $j$ | Árbol | Hojas | Coeficientes |
|:--|--:|--:|:--|--:|--:|
| $[1/5,3/10]$ | $1$ | $0$ | `wtwt0w0222w22` | 7 | 2,229 |
| $[1/5,3/10]$ | $1$ | $1$ | `2` | 1 | 441 |
| $[3/10,14/25]$ | $4/5$ | $0$ | `w22` | 2 | 882 |
| $[3/10,14/25]$ | $4/5$ | $1$ | `twwtw022222` | 6 | 2,217 |
| $[14/25,1]$ | $0$ | $0$ | `wwh2whw12122w2w22` | 9 | 2,325 |
| Total | | | | 25 | 8,094 |

Leemos cada árbol de izquierda a derecha. Las letras $\mathtt h,\mathtt t,\mathtt w$ bisecan los intervalos actuales de $\sigma,t,z$, respectivamente. El hijo inferior precede al superior. Cada dígito termina una rama. Los dígitos $0,1,2$ seleccionan $y-z^2,-H,G$. En el orden $(\sigma,t,z)$, las cotas de grado son $(1,1,2)$ para el primer polinomio y $(3,3,4)$ y $(6,6,8)$ para los otros dos cuando $k\ne0$. Para $k=0$, estas últimas cotas se reducen a $(3,2,4)$ y $(6,4,8)$. En el dígito 0 exigimos positividad estricta, lo que excluye la caja. En los otros dos exigimos no negatividad.

Para reproducir el cálculo, transformamos cada hoja por una aplicación afín a $[0,1]^3$. Si el polinomio elegido tiene coeficientes ordinarios $c_\alpha$ y cotas de grado $d$, los números que se deben comprobar son
$$
 B_i=\sum_{\alpha\le i}c_\alpha
 \prod_{\nu=1}^3\frac{\binom{i_\nu}{\alpha_\nu}}{\binom{d_\nu}{\alpha_\nu}}
 \qquad(0\le i\le d).
$$
Estos son los coeficientes en la base producto de Bernstein, cuyos elementos son no negativos y suman uno. Por ejemplo, $\mathtt{w22}$ requiere dos pruebas de $G$, con una división en $z=3/5$ y $7\cdot7\cdot9=441$ coeficientes en cada prueba. Las primeras cuatro filas tienen tres exclusiones y trece pruebas de $G$. La última fila tiene dos pruebas de $-H$ y siete de $G$. Así, el número de coeficientes es
$$
 3\cdot12+13\cdot441+2\cdot60+7\cdot315=8{,}094 .
$$
Todos tienen los signos requeridos. El desarrollo directo y la interpolación racional dan coeficientes idénticos. La demostración en Lean verifica la misma subdivisión mediante aritmética polinómica. Sustituye una coordenada de $[a,b]$ por $(a+bu)/(1+u)$ para $u\ge0$ y elimina denominadores positivos. Los extremos superiores se obtienen por continuidad. El cálculo usa el término cúbico completo de $H$. Cuando $k=0$, las dos elecciones de $j$ coinciden. Esto demuestra (14) y por tanto (12).

*Demostración del Teorema 1.1.* El Lema 3.2 cubre el primer intervalo. En el intervalo restante, (10) y (12) darían $B\ge H_\sigma P+k(\mathcal L-\lambda P)\ge H_\sigma P$, una contradicción. Queda demostrada la cota $\sigma/3$. Al tomar el mayor entre este radio y (9) obtenemos la afirmación sobre la caja cerrada. El corte del grafo completo de la Sección 1.2 da tanto el límite como el ínfimo. $\square$

## 5. Casi igualdad en la desigualdad local

*Demostración de la cota inferior del Teorema 1.2.* Supongamos que para algún $0<c<1/2$ fijo existe una sucesión con $\sigma\downarrow0$ y $\Delta<c\sigma W$. Pasamos a subsucesiones cada vez que necesitamos la convergencia de un escalar acotado. Todas las estimaciones con o pequeña de las Secciones 5–7 se refieren a esta sucesión. Conservamos $x,y,q$ para los parámetros variables y denotamos sus límites con una barra.

Normalizamos $\phi$ de modo que $Y=n$. En efecto, multiplicar $X$ por un escalar positivo y $\phi$ por su cubo preserva la optimalidad. Como $-\phi_{ij}\le l_i+l_j$, tenemos $P\le nY$ y $W=2P+\Delta$. Al combinar estas relaciones con (6) obtenemos
$$
 \Delta=O(\sigma n^2),\qquad
 \frac{P}{n^2}\ge\frac1{4c}-o(1)>\frac12,\qquad
 \sum_i l_i d_i=o(n^2). \tag{15}
$$
Primero eliminaremos los pesos $l_i$ de la última estimación.

### 5.1. Comparación de los extremos de una arista activa

Para cada $ij$ activa sean $U=\max(a_i,a_j)$ y $\gamma_{ij}=|a_i-a_j|/U$. Para dos vértices cualesquiera escribimos $\kappa_{iz}=|l_i-l_z|/(l_i+l_z)$, con valor cero cuando ambos niveles se anulan. Afirmamos que
$$
 \sum_{ij\ \mathrm{active}} X_{ij}U^2\gamma_{ij}^4=o(n),\qquad
 \sum_{iz\in E}s_{iz}\kappa_{iz}^4=o(n^2). \tag{16}
$$

Para la primera afirmación consideremos una cara $ijz$ con $ij$ activa y denotemos por $a,b,c'$ los tres valores de $a$ en ese orden. En la arista $iz$ asignamos la mitad de la cantidad sin usar $1-(p+p')/2$ de (5) al extremo $i$. Distribuimos esta mitad entre las aristas activas incidentes en él en proporción a $X_{ij}/a$. Junto con (4), esto da la siguiente cota inferior para la cantidad sin usar por unidad de $X_{ij}$
$$
 \frac{2-p-p'}{4a}+
 \frac{(b-\alpha)^2(2b+\alpha)}{4\alpha H_{ijz}}
 \ \ge\ \frac{\gamma_{ij}^4}{864U}. \tag{17}
$$
En efecto, escribimos $\gamma=\gamma_{ij}$. Si $|p-1|\ge2\gamma/5$, basta (5). En caso contrario $p>3/5$, $\alpha\le5U/3$ y $|\alpha-a|\le2\gamma U/3$. Por tanto $|b-\alpha|\ge\gamma U/3$ y $H_{ijz}=b^3+(\alpha^3+3a^2\alpha)/2\le6U^3$. El segundo término por sí solo vale al menos $\gamma^2/(216U)$.

Multiplicamos (17) por $X_{ij}s_{iz}$ y usamos la estimación correspondiente en $jz$. Los términos con holgura nula no contribuyen. Como $s_{ij}=0$,
$$
 s_{iz}+s_{jz}=2H_{ijz}+\phi(ijz)\ge2U^3.
$$
Hay al menos $n/2$ elecciones de $z$. Para una arista fija, la asignación total utiliza a lo sumo una vez la cantidad disponible en cada extremo, pues $\sum_j X_{ij}=a_i$. Por (6) queda probada la primera afirmación de (16). Para la segunda, $F(p)=l_i/(l_i+l_z)$ y $F(1)=1/2$, de modo que $\kappa_{iz}\le2|p-1|$. Basta aplicar (5) directamente a $(1-\Omega_{iz})s_{iz}$.

Elegimos una arista activa con probabilidad $m_{ij}/n$ y la orientamos uniformemente al azar. La marginal en $i$ es $f_i/n$, donde $f_i=\tfrac12\sum_j m_{ij}$. Si orientáramos con probabilidades proporcionales a $a_i^2,a_j^2$, obtendríamos la marginal $l_i/n$. De hecho,
$$
 \sum_i|f_i-l_i|
 \le\sum_{ij}X_{ij}|a_i^2-a_j^2|
 \le2\sum_{ij}X_{ij}U^2\gamma_{ij}=o(n),
$$
por la desigualdad de Hölder, (16) y $\sum X_{ij}U^2\le n$. Como toda arista activa es roja, (7) da
$$
 P\le\sum_i l_iR_i
 =\frac12\sum_{ij}m_{ij}(R_i+R_j)+o(n^2)
 \le\frac{1+y}{2}n^2+o(n^2).
$$
Por (15), $\bar y>0$ y $\bar q=(1+\bar y)/2>1/2$. Esta desigualdad estricta permite aplicar el siguiente argumento de intersección.

### 5.2. Un nivel común

Para cada $\varepsilon>0$ fijo, las aristas activas con $\gamma_{ij}\ge\varepsilon$ tienen masa total respecto de $m$ igual a $o(n)$. En las demás, $\kappa_{ij}\le3\varepsilon$. Si $ijz$ es una cara y $\kappa_{iz}\ge4\varepsilon$, entonces $\kappa_{jz}\ge\varepsilon$ por la desigualdad triangular para $\kappa$ (en niveles positivos se deduce de la fórmula de adición de $\tanh$ aplicada a la mitad del logaritmo del cociente). Además,
$$
 m_{ij}\le X_{ij}\left(\frac{s_{iz}}{a_i}+\frac{s_{jz}}{a_j}\right).
$$
En efecto, $s_{iz}+s_{jz}\ge2U^3$ y $a_i,a_j\le U$. En la suma, cada holgura entre niveles separados aparece con coeficiente a lo sumo dos. Por (16), la masa total de estas elecciones de $ij,z$ es $o(n^2)$.

Así, podemos elegir $\delta\downarrow0$ con suficiente lentitud para que, con $A_i=\{z:\kappa_{iz}<\delta\}$,
$$
 \sum_i l_i(qn-|A_i|)_+=o(n^2). \tag{18}
$$
Aquí usamos $q_{ij}\ge qn$ y sustituimos la marginal activa $f_i$ por $l_i$. Los vértices con nivel positivo y $|A_i|>n/2$ concentran una masa $n-o(n)$. Dos conjuntos cualesquiera de este tipo se intersecan, por lo que todos estos niveles coinciden salvo un factor $1+o(1)$. Están acotados porque cada uno es comparable a los niveles de más de la mitad de los vértices. Para concluir que el nivel común tiende a uno aún debemos descartar que una proporción positiva de los vértices tenga niveles muy pequeños.

### 5.3. Vértices con poca masa activa

Para un vértice $z$ sea $L_z=\sum_{u\in N(z)}s_{zu}$. Primero probamos que $L_z$ está acotado inferiormente por un múltiplo positivo de $n$, uniformemente en $z$. Si $u\in N(z)$, al menos $R_u-Dn$ vecinos rojos $v$ de $u$ forman una cara con $zu$. En cada una de estas caras $s_{zu}+s_{zv}\ge l_u$, por $\phi_{uv}<0$. Al sumar primero sobre $v$ y luego sobre $u\in N(z)$ obtenemos
$$
 \sum_{u\in N(z)}l_u(R_u-Dn)\le2nL_z .
$$
En la suma doble cada $s_{zu}$ aparece para a lo sumo $n$ elecciones de $v$, y cada $s_{zv}$ para a lo sumo $n$ elecciones de $u$. Para los no vecinos usamos $R_u\le(1-x)n+d_u$ y $(1-x)-D=q$. Para $v\in A_u$ tenemos $(1-\delta)l_u\le(1+\delta)l_v$. Así, incluso si $l_u$ es grande,
$$
 |A_u|l_u\le\sum_{v\in A_u}l_v+\delta |A_u|l_u+\delta\sum_{v\in A_u}l_v
 \le n+\delta n l_u+\delta n .
$$
Al sumar $l_u(qn-|A_u|)_+$ obtenemos una cota para $qn l_u$. Tras sumar sobre los no vecinos, los dos términos que contienen $\delta$ aportan a lo sumo $\delta n^2+\delta xn^2=o(n^2)$. Hay a lo sumo $xn$ no vecinos. Por (15) y (18), la suma de las dos estimaciones da
$$
 P\le\sum_u l_uR_u\le(2x+y)n^2+2nL_z+o(n^2).
$$
Como $2x+y\le1/2$, (15) prueba la cota inferior para $L_z$.

Fijemos un $\theta>0$ pequeño. Las aristas que unen niveles a lo sumo $\theta$ con niveles superiores a $3\theta$ tienen holgura total $o(n^2)$ por (16). Para las aristas $I$ cuyos dos niveles son a lo sumo $3\theta$, usamos (6) para escribir
$$
 \sum_{e\in I}s_e\le \Delta+
 \sum_{T:\,\exists e\in I,\ e\subset T}\omega_T(2H_T+\phi(T)).
$$
La contribución de los precios es a lo sumo $\Delta$. Cada arista de un triángulo de esta suma tiene al menos un extremo de nivel a lo sumo $3\theta$. La masa total respecto de $m$ de tales aristas es a lo sumo $2\sum_{l_i\le3\theta}f_i\le6\theta n+o(n)$. Cada una aparece en a lo sumo $n$ caras y $2H_T\omega_T=\tfrac32\sum_{e\subset T}m_e$. Por tanto, $\sum_{e\in I}s_e=O(\theta n^2)+o(n^2)$. La cota inferior para $L_z$ implica que a lo sumo $O(\theta n)+o(n)$ vértices tienen nivel a lo sumo $\theta$. Fuera del conjunto de nivel común de la Sección 5.2 el número de vértices de nivel superior a $\theta$ es $o(n)/\theta$. Al hacer tender $\theta$ a cero obtenemos
$$
 \sum_i|l_i-1|=o(n),\qquad \sum_i d_i=o(n^2). \tag{19}
$$
La segunda conclusión se deduce de $0\le d_i\le n$ y (15).

## 6. Reconstrucción de las tres clases

Sean $m=\lim P/n^2$ y $r=\lim n^{-2}\sum_i R_i$ a lo largo de una subsucesión. Un libro del grafo rojo es una familia de triángulos rojos que comparten una arista. Su tamaño es a lo sumo $yn$ por (1). Por (15), (19) y la cota de Edwards para libros en la formulación de Bollobás y Nikiforov [5, Corolario 2],
$$
 \frac12<m\le r\le\frac13+\bar y . \tag{20}
$$
En efecto, un grafo con más de $n^2/4$ aristas contiene un libro de tamaño al menos $2|E|/n-n/3$. En particular, $\bar y>1/6$. Tenemos $\bar q=2(1-\bar x)/3\le2/3$.

### 6.1. Emparejamiento de filas

En las aristas presentes definimos
$$
 h_{uv}=\min(1,s_{uv}/6),\qquad g_{uv}=\min(h_{uv},1-h_{uv}).
$$
En los pares ausentes, incluida la diagonal, ponemos ambas entradas iguales a cero. Escribimos $S_u=n^{-1}\sum_z h_{uz}$ y $\rho(u,v)=n^{-1}\sum_z|g_{uz}-g_{vz}|$. Si $(u,v)$ es una arista activa orientada con la distribución de la Sección 5.1 y $z$ se elige de manera independiente y uniforme, entonces
$$
 \mathbb E\,|h_{uz}+h_{vz}-\mathbf1_{\{uvz\in\mathcal F\}}|=o(1). \tag{21}
$$
En efecto, por (15) y (19) la media sobre pares ordenados de las entradas sin truncar, con valor cero fuera del grafo, es $(1-\bar x)/3+o(1)=\bar q/2+o(1)$. En una cara, $s_{uz}+s_{vz}\ge2(l_u+l_v+l_z)$. Después del truncamiento la suma de las dos entradas sigue siendo al menos $\min(1,(l_u+l_v+l_z)/3)$. Cada marginal dista $o(1)$ en variación total de la distribución uniforme. Por tanto, el déficit esperado sobre las caras es $o(1)$. La suma esperada de las dos entradas acotadas es a lo sumo $\bar q+o(1)$ y la probabilidad de una cara es al menos $q$. Esto prueba (21) y muestra que el costo medio del truncamiento es $o(1)$. En particular,
$$
 \frac1{n^2}\sum_{uv\ \text{presentes, ordenados}}
 \left|\frac{\phi_{uv}}2-(3h_{uv}-1)\right|=o(1). \tag{22}
$$

Para contar los no vecinos comunes ponemos $b_{uv}=|V\setminus(N(u)\cup N(v))|$. La fórmula exacta de la intersección mejora la primera cota de (3) a $q_{uv}\ge qn+d_u+d_v+b_{uv}$. En la deducción de (6), las dos orientaciones de una arista activa aportan entonces el término adicional
$$
 \tfrac32 X_{uv}(a_u^2+a_v^2)b_{uv}=\tfrac32 m_{uv} b_{uv}.
$$
Así, $\mathbb E\,b_{uv}/n\le 2\Delta/(3n^2)=o(1)$ bajo la distribución activa. El mismo cálculo con todo el excedente $q_{uv}-qn$ da
$$
 \frac32\sum_{uv}m_{uv}(q_{uv}-qn)
 \le\Delta+\sum_i l_i d_i-\sigma n^2/2=o(n^2).
$$
En efecto, $\sum_i l_i D_i=(1-x)n^2+\sum_i l_i d_i$ y $3q-2(1-x)=\sigma$. Ambos excedentes son no negativos. La desigualdad de Markov da ahora $q_{uv}=(\bar q+o(1))n$ y $b_{uv}=o(n)$ para una arista activa típica. Por (21),
$$
 S_u+S_v=\bar q+o(1),\qquad \rho(u,v)=o(1). \tag{23}
$$
La segunda estimación vale porque la aplicación $h\mapsto\min(h,1-h)$ identifica valores complementarios. Para cualquier par presente $ij$ con niveles típicos y $h_{ij}=o(1)$, al restar el término $h_{ij}$ en la desigualdad de la cara obtenemos de forma análoga
$$
 S_i+S_j\ge\bar q-o(1).
 \quad\text{Si }S_i+S_j=\bar q+o(1),\quad \rho(i,j)=o(1). \tag{24}
$$
En el caso de igualdad recuperamos (21) en promedio sobre $z$ para este par particular.

### 6.2. Un rectángulo con una entrada pequeña

Para vértices uniformes independientes $i,j$, cualquier $\eta_n\to0$ y cualquier $\varepsilon>0$ fijo, afirmamos que
$$
 \Pr(g_{ij}\le\eta_n,\ \rho(i,j)>\varepsilon)=o(1). \tag{25}
$$
Esto incluye los pares ausentes, a los que no se aplica (24).

Elegimos dos pares activos independientes $(u,v),(z,w)$. La ley de sus primeros extremos dista $o(1)$ en variación total de la de dos vértices uniformes independientes. Usaremos cuatro estimaciones simultáneas.

1. Los cuatro niveles son $1+o(1)$, por (19) y la estimación de las marginales.
2. Ambos pares satisfacen (23), incluidas las dos cotas de distancia entre filas.
3. Cada una de las cuatro sumas por filas y columnas del rectángulo entre los pares difiere en $o(1)$ del indicador de la cara correspondiente. Para cada suma aplicamos (21) a un par y a un solo extremo del par independiente.
4. Ninguna fila ni columna contiene dos pares ausentes. Por ejemplo, dado $(u,v)$, la probabilidad de que $z$ sea un no vecino común es a lo sumo $b_{uv}/n+o(1)$. Los otros tres casos tienen la misma cota en esperanza.

Para las tres primeras estimaciones elegimos una tolerancia común que tienda a cero con suficiente lentitud para que cada probabilidad de fallo tienda a cero. La cota de la unión da probabilidad $1-o(1)$ para la intersección. Si (25) fallara, el suceso definido por $g_{uz}\le\eta_n$ y $\rho(u,z)>\varepsilon$ intersecaría este conjunto a lo largo de una subsucesión. Elegimos uno de esos rectángulos en cada índice. Pasamos a otra subsucesión en la que todos los indicadores binarios de presencia y de cara sean constantes y las cuatro entradas converjan en $[0,1]$.

Una de las entradas límite vale cero o uno. Como toda fila y toda columna suma cero o uno, las cuatro entradas son binarias. Hay una diagonal de dos ceros *presentes*. Si dos entradas valen uno, la otra diagonal está presente porque ambas filas dan caras. Si una sola entrada vale uno, los dos ceros adyacentes están en su fila y su columna, que dan caras. Si todas las entradas se anulan, los pares ausentes forman un emparejamiento.

![De izquierda a derecha hay dos, una y ninguna entrada igual a uno. Los dos pares encerrados en círculos están presentes y su entrada límite es cero. Las filas y las columnas se pueden permutar. A la derecha, cada cruz denota un posible par ausente, registrado como cero en la matriz.](figures/rectangle.png)

Aplicamos (24) a los dos ceros presentes de esa diagonal. Las dos sumas de medias de filas valen al menos $\bar q-o(1)$ cada una y juntas valen $2\bar q+o(1)$ por (23). Por tanto, ambas aplicaciones dan igualdad asintótica. La desigualdad triangular y (23) dan $\rho(u,z)=o(1)$, lo que prueba (25).

### 6.3. El grupo de filas más pequeño

Para un $u$ típico, al menos $(1-\bar q-o(1))n$ vértices $z$ satisfacen a la vez $g_{uz}=o(1)$ y $\rho(u,z)=o(1)$. En efecto, por (21) las columnas que no dan una cara en un par activo típico tienen ambas entradas pequeñas, salvo $o(n)$ columnas. Aplicamos (25) y pasamos de la marginal a vértices uniformes. Precisamos el orden de elección de las dos tolerancias. Primero elegimos $\eta_n\downarrow0$ con suficiente lentitud para que la probabilidad de una columna que no dé una cara y cumpla $g_{uz}>\eta_n$ sea $o(1)$, por (21). Por (25), para cada entero $k\ge1$ la probabilidad de que $g_{uz}\le\eta_n$ pero $\rho(u,z)>1/k$ tiende a cero. Elegimos índices crecientes $N_k$ de la sucesión a partir de los cuales esta probabilidad sea menor que $1/k^2$. Para los índices de $N_k$ a $N_{k+1}-1$ usamos la tolerancia de distancia $1/k$. Aquí el índice cuenta los términos de la sucesión, independientemente del número de vértices.

La fracción esperada de columnas malas de un par activo es ahora $o(1)$. La desigualdad de Markov, con umbral igual a la raíz cuadrada de esa esperanza, deja una probabilidad excepcional $o(1)$. Cada par restante tiene $(1-\bar q+o(1))n$ columnas que no dan una cara. El primer extremo de cualquiera de esos pares tiene al menos $(1-\bar q-o(1))n$ columnas que cumplen ambas cotas. Al transferir esta propiedad de los vértices a la ley uniforme descartamos solo $o(n)$ vértices. Eliminar sus columnas cuesta otros $o(n)$ por fila.

Elegimos un conjunto maximal de centros típicos separados por más del doble de la tolerancia para $\rho$. Las bolas de radio igual a la tolerancia son disjuntas y cada una tiene tamaño relativo al menos $1-\bar q-o(1)\ge1/3-o(1)$. Hay a lo sumo tres centros. Las bolas de radio doble cubren los vértices típicos. Pasamos a una subsucesión, fusionamos los centros cuyas distancias tienden a cero y asignamos cada vértice típico a un centro que lo cubra. Cada grupo resultante tiene diámetro $o(1)$ y masa límite al menos $1-\bar q$. Los grupos distintos se mantienen a distancia positiva.

En cada producto de dos grupos las entradas de $g$ difieren de una constante en $o(1)$ en media absoluta. En efecto, sustituir primero la fila y luego la columna por copias independientes en los grupos respectivos cuesta a lo sumo los diámetros divididos por las masas de los grupos opuestos. En un bloque diagonal la constante límite es cero por la abundancia de entradas pequeñas que acabamos de probar. Fuera de la diagonal es positiva por (25). Los pares activos quedan en un mismo grupo con probabilidad $1-o(1)$ por (23).

Supongamos que hay al menos dos grupos. Sea $A_0$ uno de tamaño mínimo y masa límite $b\in[1-\bar q,1/2]$. Para un $u\in A_0$ típico la fracción de todos los vértices $z$ con $uz$ presente y $h_{uz}=o(1)$ es al menos
$$
 1-2S_u-\bar x-o(1). \tag{26}
$$
Para verlo, mantenemos $u$ fijo y tomamos un par activo $(z,w)$ al azar. La versión condicional de (21) vale salvo para $o(n)$ elecciones de $u$. La suma de las dos entradas tiene esperanza $2S_u+o(1)$, de modo que con probabilidad al menos $1-2S_u-o(1)$ ambas son pequeñas. Al pasar a la marginal de $z$ y descontar los no vecinos obtenemos (26). Todos salvo $o(n)$ de estos vértices pertenecen a $A_0$.

Si una fracción positiva de este grupo satisficiera $S_u\le\bar q/2-\varepsilon$, elegiríamos un $u$ típico entre ellos. Por (26) tiene al menos $(\bar q/2-o(1))n$ vecinos en $A_0$ unidos a él por pares presentes de entrada pequeña, pues $1-\bar q-\bar x=\bar q/2$. Por (24) casi todos satisfacen $S_z\ge\bar q/2+\varepsilon/2$. Estos vértices tienen masa total a lo sumo $b/2+o(1)$, ya que por (23) un par activo del grupo no puede tener dos extremos de este tipo. Esto contradice $\bar q>b$. Así, los valores bajos son despreciables y (23) excluye también los valores altos.

Ahora dos vértices típicos de $A_0$ tienen allí un vecino típico común unido a ambos por pares presentes de entrada pequeña, pues cada uno tiene al menos $(\bar q/2-o(1))n$ opciones. Ambos pares alcanzan la igualdad en (24). Fuera de $A_0$ las sumas de sus filas con la del vecino común se acercan a uno en media porque las entradas límite de $g$ fuera de la diagonal son positivas. Al restar vemos que las dos filas originales de $h$ coinciden en media fuera de $A_0$. Para un par activo de $A_0$ también son complementarias allí por (21). En consecuencia, $h=1/2+o(1)$ en media entre $A_0$ y su complemento.

En los pares presentes $(1-3h)_+\le1-h$, con una pérdida de $1/2$ en $h=1/2$. Al contar los dos órdenes de un par que cruza el corte, (22) da
$$
 m\le1-\bar x-\bar q/2-b(1-b)
 =\bar q-b(1-b)\le\bar q^2\le4/9 .
$$
Esto contradice (20).

### 6.4. El grupo restante

Hay un solo grupo, así que la media de $g$ tiende a cero. Por (22), $\phi/2$ dista en media $o(1)$ de $-1$ en las aristas rojas y de $2$ en las azules. En efecto, un desacuerdo de signo con el valor límite más próximo cuesta al menos una unidad de error. Como el precio medio tiende a cero, $r=2(1-\bar x)/3=\bar q$. Al sustituir $\bar q=(1+\bar y)/2$ en (20) obtenemos necesariamente $\bar y=1/3$ y $\bar x=0$.

Los grados rojos son ahora $(2/3+o(1))n$ en casi todos los vértices. Para comprobarlo sumamos (7) sobre las aristas rojas, obtenemos $\sum_i R_i^2\le An\sum_i R_i/2$ y usamos $r=2/3$. Elegimos una arista roja $ab$ cuyos dos grados sean típicos. Sus vecindades rojas se intersecan en $(1/3+o(1))n$ vértices por inclusión y exclusión y por la cota para libros. Denotemos por $N_R$ las vecindades rojas. Los tres conjuntos
$$
 V\setminus N_R(a),\qquad N_R(a)\setminus N_R(b),\qquad
 N_R(a)\cap N_R(b)
$$
tienen todos tamaño $(1/3+o(1))n$. Para un vecino rojo típico $v$ de $a$, la unión $N_R(a)\cup N_R(v)$ deja fuera $o(n)$ vértices por el mismo cálculo. Así, casi todos los pares del primer conjunto a los otros dos son rojos. Al aplicar este argumento en $b$ cubrimos los pares entre los dos últimos conjuntos. Por la densidad roja total quedan solo $o(n^2)$ aristas rojas dentro de los tres conjuntos. Hemos recuperado una partición para la que $\phi/2$ difiere, con error total $o(n^2)$, del precio $2$ dentro de las clases y $-1$ entre ellas.

## 7. El costo de modificar el precio tripartito

La aproximación de la Sección 6.4 no tiene una tasa prefijada. Un error $o(n^2)$ aún podría superar a $\sigma n^2$. En esta sección acotamos el error y la holgura en una misma desigualdad.

**Lema 7.1.** Supongamos que $x,\sigma\to0$ y que un precio dista, en suma absoluta sobre las aristas presentes, $o(n^2)$ de un precio de tres clases $\psi$, igual a $2$ dentro de ellas y a $-1$ entre ellas, con cada clase de tamaño $n/3+o(n)$. Entonces
$$
 \liminf \frac{\Delta}{\sigma W}\ge\frac34 .
$$

*Demostración.* Aplicaremos este lema al precio $\phi/2$ de la Sección 6.4. En esta demostración denotamos por $p$ el precio considerado. Minimizamos su error absoluto en las aristas presentes sobre todas las particiones en tres clases y todos los múltiplos positivos de sus precios modelo. Existe un mínimo porque el error inicial es $o(n^2)$ y la masa absoluta de cada modelo está acotada superior e inferiormente por múltiplos positivos de $n^2$. Las escalas que pueden mejorar el error inicial se mantienen alejadas de cero y acotadas superiormente. Cada cambio de signo cuesta una cantidad fija en la suma de los dos errores. Así, solo $o(n^2)$ pares cambian de signo, la escala minimizante tiende a uno y la suma de los cuadrados de las nuevas proporciones de clase tiende a $1/3$. Las tres clases siguen asintóticamente equilibradas. Dividimos $p$ por la escala óptima.

En esta sección dividimos las sumas sobre vértices, pares no ordenados y ternas por $n,n^2,n^3$, respectivamente, salvo indicación en contrario. Escribimos
$$
 d_{uv}=p_{uv}-\psi_{uv},\quad \mathcal E=n^{-2}\sum_{uv\in E}|d_{uv}|,\quad
 u_0=\mathcal E+x+\sigma,\quad \omega=u_0^{1/10}.
$$
Sean $\Delta_0=n^{-2}\sum p_{uv}$ y $W_0=n^{-2}\sum|p_{uv}|$. Buscamos un error $o(u_0)$ que podamos absorber al final.

### 7.1. Los vértices ordinarios

En la partición completa una terna que corta las tres clases tiene suma modelo $-3$. Si sus tres pares están presentes con errores de valor absoluto a lo sumo $1/2$, la terna está prohibida. Los pares ausentes y aquellos con error mayor tienen masa $O(u_0)$. Al sumar sobre las bases entre dos clases vemos que la tercera clase tiene masa a lo sumo $y+O(u_0)$, pues la masa de las bases está separada de cero. Las tres masas son por tanto $1/3+O(u_0)$. En esas mismas bases la tercera clase ha consumido todo el margen de caras ausentes, medido en unidades de ternas, salvo $O(u_0)$. Cada terna que corta exactamente dos clases tiene dos bases entre clases. En consecuencia, las ternas de este tipo que no son caras también tienen masa $O(u_0)$, incluidas las repeticiones, pues $1/n\le x$.

Separamos en $S$ los vértices cuyo error absoluto incidente supera $\omega n$. Su masa $e$ es a lo sumo $2\mathcal E/\omega\le2\omega^9$. Llamamos núcleo al conjunto de vértices restantes. Las masas de sus clases $a_1,a_2,a_3$ son $1/3+O(e+u_0)$. Para índices suficientemente grandes, cada arista presente del núcleo pertenece a por lo menos $n/4$ caras del núcleo que cortan exactamente dos clases. En efecto, las dos clases posibles tienen masa conjunta $2/3+o(1)$ y perdemos a lo sumo $2x+y$ por pares ausentes y caras prohibidas. En estas caras los tres errores tienen suma no negativa. Al sumar sobre los terceros vértices y usar las dos cotas por filas obtenemos $d_{ij}\ge-8\omega$.

Ponemos $\zeta=48\omega$ y $f_{ij}=\min(d_{ij},\zeta)$ en las aristas del núcleo, y cero en sus demás pares. Sea $H_{\mathrm{exc}}$ la masa del exceso descartado $(d_{ij}-\zeta)_+$ en las aristas del núcleo. En cada cara del núcleo que corta dos clases, los tres valores de $f$ aún tienen suma no negativa, pues una entrada truncada domina dos posibles déficits.

Para $i\ne j$ elegimos de forma independiente y uniforme $v,v'$ en la clase $i$ del núcleo y $z$ en la clase $j$ del núcleo. Ponemos
$$
 G_{ij}=f_{vv'}+f_{vz}+f_{v'z},\qquad A_0=\sum_{i\ne j}\mathbb E|G_{ij}|.
$$
Las partes negativas tienen esperanza total $O(\zeta u_0)=o(u_0)$ por el conteo anterior en la partición completa. En $\sum_{i\ne j}\mathbb E G_{ij}$ cada media interna aparece dos veces y cada media entre clases cuatro veces. Las medias de los valores absolutos son $O(\mathcal E)$. Al sustituir las proporciones de clase por $1/3$ obtenemos
$$
 n^{-2}\sum_{\text{aristas del núcleo}}d_{ij}=A_0/36+H_{\mathrm{exc}}+o(u_0). \tag{27}
$$

También necesitamos una estimación absoluta tras el cambio de escala. Sustituimos $z$ por una copia independiente $z'$ en $G_{ij}$ y ponemos $h(v)=f_{vz}-f_{vz'}$. Entonces $\mathbb E|h(v)+h(v')|\le2A_0$. Para una tercera copia independiente $v''$ usamos
$$
 2h(v)=(h(v)+h(v'))+(h(v)+h(v''))-(h(v')+h(v'')).
$$
Se sigue que $\mathbb E|h(v)|\le3A_0$. Intercambiando además las clases vemos que cada bloque entre clases dista en media $O(A_0)$ de su media $b_{ij}$. La ecuación de $G_{ij}$ sitúa el bloque interno correspondiente a distancia $O(A_0)$ de $-2b_{ij}$. Al comparar las dos elecciones de $j$ vemos que todas las medias entre clases coinciden salvo $O(A_0)$. En consecuencia, $f$ difiere de $\beta\psi$ en un error total normalizado $O(A_0)$ para $\beta=-b_{12}=O(\mathcal E)$. Compararemos la escala minimizante con $1+\beta$.

### 7.2. Un vértice excepcional

Para $z\in S$, solo en esta subsección, asignamos masa $3/n$ a cada uno de sus vecinos del núcleo. Sean $w_v=p_{zv}$, $W_z=\int w_v$, $U_z=\int|w_v|$. Sea $D_z$ la menor integral de $|w_v-\psi_i(v)|$ entre los tres perfiles $\psi_i(v)=3\mathbf1_{\{v\text{ en la clase }i\}}-1$. Denotemos por $C_z$ el número ponderado de pares no ordenados de estos vecinos que pertenecen a clases distintas y forman una cara con $z$, cada par con peso $9/n^2$. Para $\delta=\omega^2$ y cierta constante absoluta $c_0>0$ probamos
$$
 \begin{aligned}
 W_z&\ge\tfrac32(C_z-2)-O(\delta)(1+U_z),\\
 W_z&\ge c_0D_z-O(\delta)(1+U_z).
 \end{aligned} \tag{28}
$$
La primera cota compensa las caras adicionales. La segunda compensa el error de asignar $z$ a una clase.

Descartamos temporalmente los vecinos del núcleo cuyo error de fila supera $\delta^2 n$. Su masa es $O(\mathcal E/\delta^2)=O(\delta)$. En el enlace de $z$ conservamos solo los pares de vértices restantes con $|d_{ij}|\le\delta$. Por esta restricción cada vértice conservado pierde a lo sumo una masa adicional $3\delta$ de vecinos. Por (3) su grado restante es al menos $2-O(\delta)$ y su grado hacia otras clases al menos $1-O(\delta)$. Cada clase tiene masa $1+O(\delta)$ y el conteo $C_z$ cambia en $O(\delta)$.

Aumentamos en $\delta$ los precios conservados. En las aristas restantes del enlace los precios trasladados suman al menos uno entre clases y al menos $-2$ dentro de una clase. Incluso para un vértice descartado la parte negativa original es $O(1+U_z)$. En efecto, por la cota de fila original $\omega n$ y (3) tiene una masa constante positiva de vecinos en el enlace para los que el precio del par del núcleo tiene valor absoluto a lo sumo tres. La suma de las desigualdades de las caras sobre esos vecinos prueba la afirmación. Así, la masa negativa descartada y el traslado cuestan $O(\delta)(1+U_z)$. Podemos restituir al final la masa positiva descartada, porque aumenta la distancia a un perfil acotado a lo sumo en esa masa más $O(\delta)$.

Sea $m_0$ el menor precio trasladado, $\ell$ la masa por debajo de $1/2$ y $W'$ la suma trasladada. Ponemos $R=K_1\delta$, con $K_1$ suficientemente grande para que la masa conservada esté en $[3-R,3+R]$, cada clase tenga masa a lo sumo $1+R$ y cada grado restante sea al menos $2-R$. El vértice de precio mínimo tiene al menos $1-2R$ unidades de vecinos en otras clases. Tenemos $|m_0|\le K_2(1+U_z)$ por la cota de la parte negativa y la masa del conjunto conservado. En particular, todo error de tamaño $O(R)(1+|m_0|)$ es $O(\delta)(1+U_z)$. Denotamos esta última escala por $\xi=\delta(1+U_z)$.

Si $m_0\ge1/2$, entonces $W'\ge(3-R)/2$. En caso contrario al menos $1-2R$ unidades de masa alta tienen valor al menos $1-m_0$. Así, $\ell\le2+3R$ y
$$
 \begin{aligned}
 W'&\ge m_0\ell+\tfrac12(3-R-\ell)+(1-2R)(1/2-m_0)\\
 &\ge 2-\ell/2+m_0(\ell-1)-O(\xi).
 \end{aligned}
$$
Para $\ell\le1$ esto da $W'\ge3/2-O(\xi)$. Para $\ell\ge1$ y $m_0<-1$, al menos $(\ell-1-2R)_+$ unidades de masa baja son vecinas del mínimo, pues a lo sumo $1+2R$ unidades de masa conservada quedan fuera de su vecindad. Tienen valor al menos $-2-m_0$ en lugar de $m_0$. Al sumar la mejora $2(-1-m_0)_+(\ell-1-2R)_+$ obtenemos
$$
 W'\ge\tfrac32(2-\ell)+|1+m_0|(\ell-1)-O(\xi)
 \qquad (1\le\ell\le2+3R). \tag{29}
$$
Dos vértices bajos de clases distintas no forman una arista conservada del enlace. Concentrar la masa baja en clases de capacidad $1+R$ minimiza sus pares entre clases porque maximiza la suma de los cuadrados de sus tres masas de clase. Perdemos por tanto al menos $(\ell-1)_+-O(R)$ unidades de pares entre clases. Se sigue que $C_z\le3-(\ell-1)_++O(\delta)$. Para $\ell\le1$ usamos la cota $3/2-O(\xi)$ y para $\ell\ge1$ usamos (29). Esto prueba la primera desigualdad de (28) una vez restituidos los vértices descartados.

Para la segunda tomamos $E'=W'+K\delta(1+U_z)$ con $K$ suficientemente grande para dominar los errores anteriores. Elegimos $K$ también suficientemente grande para absorber el posible término negativo $\tfrac32(2-\ell)\ge-9R/2$. Si $E'$ es pequeño, entonces $\ell>1$, pues $W'\ge3/2-O(\xi)$ para $\ell\le1$. Ahora (29) da primero $2-\ell\le 2E'/3$. Al combinar esta cota con $\ell\le2+3R$ vemos que $\ell-1$ está separado de cero, por lo que (29) fuerza $\ell=2+O(E'+\delta)$ y $m_0=-1+O(E'+\delta)$. Al menos $1-O(\delta)$ unidades de masa alta tienen valor al menos $2-O(E'+\delta)$. Como la suma es a lo sumo $E'$, la distancia total a dos en los vértices altos y a $-1$ en los bajos es $O(E'+\delta)$. Cada clase que contiene un vértice bajo tiene solo $O(E'+\delta)$ de masa alta, pues ese vértice necesita al menos $1-O(\delta)$ de masa alta fuera de su clase. Así, una clase contiene casi todos los vértices altos, lo que da el perfil requerido.

Si $E'$ está separado de cero, la distancia a cualquier perfil es $O(E')$. Para $m_0\ge-1$ esto se deduce acotando directamente la masa negativa. Para $m_0<-1$ el mínimo tiene una unidad de vecinos de valor al menos $1-m_0$ y otra de valor al menos $-2-m_0$, salvo los mismos errores. La masa restante tiene valor al menos $m_0$. Por tanto, $W'\ge-1-m_0-O(\delta)(1+U_z)$, lo que vuelve a controlar la masa negativa. Al restituir los precios descartados obtenemos (28).

### 7.3. Conteo de extensiones de pares entre clases

Para un par $ij$ entre clases del núcleo asignamos carga $Q_{ij}=1$ a una arista ausente y a una arista presente le asignamos la carga
$$
 Q_{ij}=\min\left(1,\frac{(d_{ij}-\zeta)_+}{3-3\zeta}\right).
$$
Denotemos por $T_{ab}$ la suma de las cargas entre clases del núcleo de masas $a,b$, dividida por $n^2$, y por $T$ la suma sobre los tres pares de clases. Si $b_0$ es el número normalizado de aristas ausentes entre clases del núcleo, entonces
$$
 T\le b_0+H_{\mathrm{exc}}/(3-3\zeta)=O(u_0). \tag{30}
$$
Cada cara transversal del núcleo tiene carga total al menos uno, pues sus errores suman al menos tres.

Para un par $ij$ entre clases y un tercer vértice $v$ ponemos $M_{ij}(v)=1-Q_{ij}$ si $ijv$ es un triángulo del grafo que no es cara, y cero en caso contrario. La suma sobre $v$ es a lo sumo $(1-Q_{ij})yn$. En una terna transversal tenemos $3\le3\sum Q+\sum M$, con las sumas sobre sus tres bases. Para un par ausente o una cara basta el primer término. En un triángulo prohibido $\sum M=3-\sum Q$. Para $z\in S$ tenemos en cambio
$$
 1\le Q_{ij}+M_{ij}(z)+\mathbf1_{\{ijz\in\mathcal F\}}
 +\mathbf1_{\{iz\notin E\}}+\mathbf1_{\{jz\notin E\}} .
$$
La tercera clase y $S$ son disjuntas. Sumamos los dos conteos antes de usar el margen $(1-Q_{ij})yn$. Si $(a,b,d)$ recorre cíclicamente las tres masas del núcleo y $\int_S$ denota $n^{-1}\sum_{z\in S}$, obtenemos
$$
 \sum_\mathrm{cyc} ab(d+e-y)
 \le\sum_\mathrm{cyc}(3d+e-y)T_{ab}+\frac19\int_S C_z+2ex.
$$
El último término acota las aristas faltantes en $S$ por la hipótesis de grado. En la suma de la izquierda sustituir $ab$ por $1/9$ cuesta $O((e+u_0)^2)=o(u_0)$. Además, $3d+e-y=2/3+o(1)$ y $\sum_\mathrm{cyc}(d+e-y)=\sigma+4x+2e$. Por tanto,
$$
 \sigma+4x\le6T+\int_S(C_z-2)+o(u_0). \tag{31}
$$

### 7.4. Balance de los errores

El modelo completo del núcleo, con peso mitad en cada entrada diagonal, tiene suma $\sum a_i^2-\sum_{i<j}a_i a_j\ge0$. Faltan a lo sumo $x$ unidades de incidencias ordenadas, incluida la diagonal. Un par ausente entre clases ahorra dos de estas incidencias y elimina un precio $-1$. Sea $b_{\mathrm{in}}$ la masa de pares internos ausentes del núcleo, con cada par diagonal contado con peso mitad. Entonces $2b_{\mathrm{in}}+2b_0\le x$. Eliminar estos pares reduce la suma en $2b_{\mathrm{in}}-b_0\le x-3b_0$ y deja al menos $-x+3b_0$.

Sea $F_0$ el error absoluto normalizado en las aristas internas de $S$. Cada una de estas aristas se extiende a una masa constante positiva de vértices del núcleo por (3). Al promediar la desigualdad de la cara sobre estas extensiones acotamos su parte negativa por $O(U_z+U_{z'})$. Como $\int_S U_z=O(e+\mathcal E)$, la masa negativa dentro de $S$ es $O(e(e+\mathcal E))=o(u_0)$. La contribución con signo de estas aristas es $F_0+o(u_0)$.

Para el error absoluto comparamos el modelo minimizante con un único competidor. Mantenemos en su lugar cada vértice del núcleo, usamos la escala $1+\beta$ de la Sección 7.1 y asignamos cada $z\in S$ a una clase que alcance $D_z$. La escala es positiva porque $\beta=O(\mathcal E)$. En las aristas del núcleo,
$$
 n^{-2}\sum |d_{ij}-\beta\psi_{ij}|
 \le n^{-2}\sum|f_{ij}-\beta\psi_{ij}|+H_{\mathrm{exc}}\le O(A_0)+H_{\mathrm{exc}}.
$$
En las aristas que unen $S$ con el núcleo, la asignación a escala uno cuesta exactamente $\tfrac13\int_S D_z$, pues la integral sobre la estrella da masa $3/n$ a cada vecino. El cambio de escala altera ese costo a lo sumo en $2e|\beta|=o(u_0)$. En las aristas internas de $S$ la desigualdad triangular acota el nuevo error por $F_0+O(e^2)$, ya que solo cambian los valores acotados del modelo. El mínimo $\mathcal E$ es a lo sumo la suma de estos tres costos. Para la suma con signo usamos la partición original y (27). Así,

$$
 \begin{aligned}
 \mathcal E&\le O(A_0)+H_{\mathrm{exc}}+F_0+\tfrac13\int_S D_z+o(u_0),\\
 \Delta_0&\ge-x+3b_0+A_0/36+H_{\mathrm{exc}}+F_0+\tfrac13\int_S W_z-o(u_0).
 \end{aligned} \tag{32}
$$
Fijemos $1/4<\lambda<1/2$. Combinamos las desigualdades de (28) con pesos $2\lambda$ y $1-2\lambda$. El error integrado es $O(\delta(e+\mathcal E))=o(u_0)$. Al aplicar (31) y luego (30) obtenemos
$$
 \begin{aligned}
 \Delta_0\ge{}&\lambda\sigma+(4\lambda-1)x+(3-6\lambda)b_0+A_0/36\\
 &+\left(1-\frac{2\lambda}{1-\zeta}\right)H_{\mathrm{exc}}+F_0+
 \frac{c_0(1-2\lambda)}3\int_S D_z-o(u_0).
 \end{aligned}
$$
Para $\lambda$ fijo, la primera línea de (32) da ahora $\Delta_0\ge\lambda\sigma+c_\lambda(x+\mathcal E)-o(u_0)$ para algún $c_\lambda>0$. Como $u_0=x+\mathcal E+\sigma$, esto absorbe el error incluso cuando $\mathcal E$ supera a $\sigma$. Tomamos primero el límite inferior y luego hacemos $\lambda\uparrow1/2$. Puesto que $W_0\to2/3$, se sigue el lema. $\square$

*Conclusión de la demostración del Teorema 1.2.* El precio recuperado en la Sección 6.4 satisface el Lema 7.1 al dividirlo por dos, operación que deja $\Delta/W$ inalterado. Su cota inferior $3/4$ contradice $\Delta/(\sigma W)<c<1/2$. La construcción de cuatro partes de la Sección 1.2 da la desigualdad inversa. $\square$

## 8. Entropía después de una prescripción

Sea $C=(G,\mathcal F)$ y sea $A$ su matriz de incidencia entre aristas y caras. Usamos logaritmos naturales y ponemos
$$
 S^*(C,b)=\max_{Aw=b,\ w\ge0}-\sum_T w_T\log w_T,\qquad
 \Phi(C)=S^*(C,\mathbf1)-2|E|/3 ,
$$
con $0\log0=0$. El artículo B [7, Proposición 8.1] expresa la variación de $\Phi$ bajo una prescripción mediante una entropía relativa. Calculamos el primer término no nulo de esa entropía relativa. En toda esta sección $\sigma>0$ es fijo.

### 8.1. Cotas uniformes de los pesos en una caja menor

**Proposición 8.1.** Fijemos $0\le\rho<r_0(\sigma)$ como en (9). Bajo (1), para $\|b-\mathbf1\|_\infty\le\rho$ el maximizador $\mu$ es único y tiene potenciales $\lambda$ que satisfacen
$$
 \log(n\mu_T)=(A^\top\lambda)_T,\qquad
 \|\lambda\|_\infty\le B_{\mathrm{pot}},\qquad c_1/n\le\mu_T\le C_1/n,
$$
donde $B_{\mathrm{pot}},C_1,c_1>0$ dependen solo de $\sigma,\rho$.

*Demostración.* Primero construimos pesos factibles acotados superior e inferiormente por múltiplos constantes positivos de $1/n$. Elegimos $\epsilon,\gamma>0$ tan pequeño que $\rho+\epsilon+\gamma<r_0(\sigma-3\gamma)$ y $\sigma>3\gamma$. La construcción también sirve para demandas a distancia a lo sumo $\epsilon$ de $b$.

Asignamos peso $\gamma/n$ a cada cara y restamos de la demanda las cargas que estos pesos inducen en las aristas. El residuo difiere de uno en a lo sumo $\rho+\epsilon+\gamma$. Promediamos $n$ soluciones para este mismo residuo. Antes de cada ronda excluimos las caras cuyo peso acumulado en rondas anteriores sea al menos $(1+\rho+\epsilon)/\gamma$. En cada arista la carga acumulada es a lo sumo $n(1+\rho+\epsilon)$, de modo que allí excluimos a lo sumo $\gamma n$ caras. Esto cuesta a lo sumo $3\gamma$ de holgura. La ecuación (9) proporciona entonces la siguiente solución. Una cara solo puede superar el umbral en la carga de una ronda, a lo sumo $1+\rho+\epsilon$. Al promediar y restituir los pesos iniciales obtenemos las cotas deseadas.

Sea $\nu$ una solución de este tipo para $b$. La compacidad y la concavidad estricta dan un único maximizador, que es positivo porque en una coordenada nula la derivada por la derecha en dirección a $\nu$ es infinita. La condición de estacionariedad sobre $\ker A$ da los potenciales, pues el vector constante sobre las caras pertenece al espacio de filas de $A$. Escribimos $\Lambda_T=\log(n\mu_T)$. Tenemos
$$
 \sum_T\nu_T \Lambda_T=\sum_T\mu_T \Lambda_T\ge-|\mathcal F|/(en),\qquad
 \sum_T(\Lambda_T)_+\le n\sum_T\mu_T=O(n^3).
$$
Las cotas de $\nu$ dan $\sum_T|\Lambda_T|=O(n^3)$. El producto escalar de $\Lambda$ con la diferencia de las dos soluciones acotadas en $b\pm\epsilon\,\mathrm{sgn}(\lambda)$ da $2\epsilon\sum_e|\lambda_e|=O(n^2)$.

Para pasar de esta media a una sola arista, ponemos $s_u=n^{-1}\sum_v|\lambda_{uv}|$ sobre los vecinos. Al menos $n/4$ extensiones de $uv$ satisfacen $|\lambda_{uz}|\le8s_u$ y $|\lambda_{vz}|\le8s_v$, por (3) y la desigualdad de Markov. Su contribución a la carga da
$$
 \lambda_{uv}\le\log(4(1+\rho))+8(s_u+s_v). \tag{33}
$$
En las caras que pasan por $u$ comparamos $\mu_{uvz}$ con $p_{uvz}=n^{-1}\exp(\lambda_{vz}-8s_v-8s_z)$. Entonces $p\le4(1+\rho)/n$ y $\sum_{T\ni u}|\log(np_T)|=O(n^2)$ por la cota global. En cada una de estas caras
$$
 \log(\mu_{uvz}/p_{uvz})=(\lambda_{uv}+8s_v)+(\lambda_{uz}+8s_z).
$$
Cada sumando de la derecha depende de una sola arista incidente en $u$. Al agrupar por esa arista obtenemos
$$
 \sum_{T\ni u}(\nu_T-\mu_T)\log(\mu_T/p_T)
 =\sum_v(\lambda_{uv}+8s_v)\sum_{T\supset uv}(\nu_T-\mu_T)=0 .
$$
Solo $\nu$ y $\mu$ deben tener las mismas cargas. Como $\mu_T\log(\mu_T/p_T)\ge-p_T/e$, esto da $\sum_{T\ni u}\nu_T \Lambda_T\ge-O(n)$. Como antes, $\sum_{T\ni u}(\Lambda_T)_+=O(n^2)$, de modo que $\sum_{T\ni u}|\Lambda_T|=O(n^2)$.

En el grafo de enlace de $u$ ponemos $\alpha_v=\lambda_{uv}$. La suma de $|\alpha_v+\alpha_z|$ sobre sus aristas es $O(n^2)$ por la última estimación y la cota global de los potenciales. Cada vértice pertenece a $\Omega_\sigma(n^2)$ triángulos del enlace, pues su grado es al menos $(1+\sigma)n/2$ y dos vértices adyacentes tienen al menos $\sigma n$ vecinos comunes. En cada uno de esos triángulos
$$
 2|\alpha_v|\le |\alpha_v+\alpha_z|+|\alpha_z+\alpha_w|+|\alpha_w+\alpha_v|.
$$
Al sumar sobre los triángulos con cada elección de vértice distinguido, cada par se cuenta $O(n)$ veces. Así, $s_u=O(1)$. La ecuación (33) da una cota superior uniforme $U$ para los potenciales. La cota inferior de la carga da $\lambda_{uv}\ge\log(1-\rho)-2U$, lo que prueba la proposición. $\square$

Para demandas unitarias, la cota por exposición del artículo B [7, Sección 3] da ahora, en toda la región (1),
$$
 |\mathcal D(C)|\le\exp\big(\Phi(C)+O_\sigma(n^{3/2})\big),
$$
donde $\mathcal D(C)$ denota el conjunto de descomposiciones enteras. En efecto, el error de esa cota es a lo sumo $\pi|E|\sqrt{\max_T\mu_T}/3$. La formulación multiplicativa incluye familias vacías. Este argumento no da una cota inferior entera en la región ampliada.

### 8.2. La matriz inversa a tres distancias

**Lema 8.2.** Supongamos que $c_1/n\le w_T\le C_1/n$ y pongamos $M=A\,\mathrm{diag}(w)A^\top$. Para una constante que depende solo de $c_1,C_1,\sigma$,
$$
 |(M^{-1})_{ef}|\le B_{\mathrm{inv}}
 \begin{cases}
 1 & e=f,\\
 n^{-1} & |e\cap f|=1,\\
 n^{-2} & e\cap f=\varnothing .
 \end{cases} \tag{34}
$$

*Demostración.* Los términos de $AA^\top$ fuera de la diagonal se agrupan de manera única según el vértice común. En $u$ su matriz es la matriz de adyacencia del enlace $L_u$. Su complemento $\mathbf J-L_u$, incluida la diagonal, tiene suma de fila $D_u-q_{uv}$ en $v$. Al usar $2|ab|\le a^2+b^2$ en el complemento y el hecho de que la matriz de unos $\mathbf J$ es semidefinida positiva, obtenemos
$$
 \xi^\top AA^\top \xi\ge\sum_{uv}(3q_{uv}-D_u-D_v)\xi_{uv}^2
 \ge\sigma n\|\xi\|_2^2 .
$$
Así, $M\succeq c_1\sigma I$. Escribimos $M\xi=\upsilon$. En la estrella de $u$ tomamos el bloque principal $H_u$ y restringimos $\xi,\upsilon$ a $\xi_u,\upsilon_u$. Las terceras aristas de las caras dan
$$
 H_u\xi_u=\upsilon_u-F_u\xi,\qquad
 (F_u\xi)_{uv}=\sum_{z\in L_{uv}}w_{uvz}\xi_{vz}.
$$
Cada fila de $F_u$ tiene a lo sumo $n$ entradas y cada columna a lo sumo dos. Por tanto, $\|F_u\|_{2\to2}\le C_1\sqrt{2/n}$. La cota espectral da primero $\|\xi\|_2=O(n\|\upsilon\|_\infty)$ y luego $\|\xi_u\|_2=O(\sqrt n\|\upsilon\|_\infty)$. La ecuación de una sola fila da
$$
 c_1\sigma |\xi_{uv}|\le |\upsilon_{uv}|+\frac{C_1}{n}(\|\xi_u\|_1+\|\xi_v\|_1). \tag{35}
$$
Como $\|\xi_u\|_1\le\sqrt n\|\xi_u\|_2$, la inversa tiene suma máxima de valores absolutos por fila acotada y, por simetría, también por columna. Lo mismo vale para $H_u^{-1}$ por la cota espectral de ese bloque y la estimación de una fila dentro de él.

Para $\upsilon=\mathbf e_f$ tenemos $\|\xi\|_1=O(1)$. En un vértice $u\notin f$ el vector restringido $\upsilon_u$ se anula. La cota por columna de $F_u$ da ahora
$$
 \|\xi_u\|_1\le\|H_u^{-1}\|_{1\to1}(2C_1/n)\|\xi\|_1=O(1/n).
$$
Al sustituir en (35) obtenemos las tres cotas. $\square$

Para dos óptimos de la Proposición 8.1 tomamos como $w_T$ la media logarítmica de $\mu_T$ y $\mu'_T$, es decir, su diferencia dividida por la diferencia de sus logaritmos, con el valor común en caso de igualdad. Esta media queda entre los dos pesos. Al restar las ecuaciones de carga obtenemos la identidad exacta $b'-b=M(\lambda'-\lambda)$. Así, (34) también describe el efecto de cambiar una sola demanda.

### 8.3. La corrección cuadrática

**Teorema 8.3.** Sea $\mathcal P$ una familia de caras disjuntas en aristas, que pueden compartir vértices. Eliminamos sus aristas $F$ y conservamos todas las caras restantes para formar $J$. Escribimos $d_v=\deg_F(v)$ y $d=\max_v d_v$. Existe $r_\sigma>0$ tal que, si $d\le r_\sigma n$, se cumple lo siguiente. Sean $\mu,\psi$ los maximizadores de la entropía con demandas unitarias en $C,J$, respectivamente. Sea $u$ la restricción de $\mu$ a las caras restantes y $\ell$ su masa original en las caras perdidas. Con $A_J$ como matriz de incidencia residual, ponemos
$$
 z=\mathbf1-A_Ju,\qquad M_0=A_J\,\mathrm{diag}(u)A_J^\top .
$$
Entonces
$$
 \begin{aligned}
 \Phi(J)-\Phi(C)-\sum_{T\in\mathcal P}\log\mu_T
 &=3|\mathcal P|-\ell-\tfrac12 z^\top M_0^{-1}z\\
 &\quad+O_\sigma\left(\frac d{n^2}\sum_v d_v^2\right).
 \end{aligned} \tag{36}
$$

Para dar una fracción admisible explícita, sean $c_1/n,C_1/n$ cotas comunes de los pesos de la Proposición 8.1 para demandas unitarias con holgura al menos $\sigma/2$. Ponemos
$$
 \kappa=c_1\sigma/2,\quad K=2C_1/\kappa,\quad
 H_*=1+K+4K^2(1+K),\qquad
 r_\sigma=\min\left\{\frac{\sigma}{8},\frac{\kappa}{12H_*C_1}\right\}.
$$

*Demostración.* El primer término garantiza que $r_\sigma\le\sigma/8$. La pérdida de grado aumenta $x$ en a lo sumo $d/n$ y el margen de caras ausentes no aumenta. Así, $J$ conserva una holgura al menos $\sigma/2$. La Proposición 8.1 proporciona cotas comunes $c_1/n,C_1/n$ para $u,\psi$. En $ab$ se perdieron a lo sumo $d_a+d_b$ caras originales. En consecuencia,
$$
 0\le z_{ab}\le C_1(d_a+d_b)/n,\quad
 \sum_{b:\,ab\in E(J)} z_{ab}=O_\sigma(d_a+|F|/n),\quad
 \|z\|_2^2\le\frac{2C_1^2}{n}\sum_v d_v^2.
$$
En particular, $\|z\|_1=O_\sigma(|F|)$. Restringimos los potenciales originales a las aristas restantes. Si $\theta$ es el potencial residual menos esta restricción, entonces $r_T=\log(\psi_T/u_T)=(A_J^\top\theta)_T$ y $M\theta=z$ para las medias logarítmicas de $u,\psi$. Por los tres casos de (34),
$$
 |\theta_{ab}|\le B_\sigma\left(\frac{d_a+d_b}{n}+\frac{|F|}{n^2}\right).
$$
Por tanto, $\|r\|_\infty=O_\sigma(d/n)$ y $\|\theta\|_2=O_\sigma(\|z\|_2)$. Para comprobar la elección indicada de $r_\sigma$ conservamos las constantes del Lema 8.2. La estimación espectral da $\|\theta\|_2\le n\|z\|_\infty/\kappa$. La estimación en la estrella de $v$ da entonces
$$
 \|\theta_v\|_2\le\frac{\sqrt n}{\kappa}(1+\sqrt2 C_1/\kappa)\|z\|_\infty .
$$
Al sustituir en (35) con cota inferior $\kappa$ obtenemos $\|\theta\|_\infty\le (1+K+K^2)\|z\|_\infty/\kappa\le H_*\|z\|_\infty/\kappa$. Conservamos la constante mayor $H_*$ de la demostración formal de (34). Su término $4K^2(1+K)$ acota la masa absoluta de columna fuera de las estrellas de los dos extremos. Por tanto, $\|r\|_\infty\le 6H_*C_1d/(\kappa n)\le1/2$.

La media logarítmica dividida por $u_T$ es $\int_0^1 e^{sr_T}\,ds=1+O_\sigma(d/n)$. Cada suma de fila de $M_0$ es a lo sumo tres. Por tanto, $\|M-M_0\|_{2\to2}=O_\sigma(d/n)$. Como $M_0(\theta-M_0^{-1}z)=(M_0-M)\theta$, la cota espectral da
$$
 \|\theta-M_0^{-1}z\|_2=O_\sigma((d/n)\|z\|_2).
$$
Para la entropía relativa de los dos vectores de pesos sin normalizar esto da
$$
 \begin{aligned}
 D(\psi\|u)&=\sum_T(\psi_T\log(\psi_T/u_T)-\psi_T+u_T)\\
 &=\sum_Tu_T(e^{r_T}r_T-e^{r_T}+1)\\
 &=\tfrac12\theta^\top M_0\theta+O_\sigma((d/n)\|\theta\|_2^2)\\
 &=\tfrac12 z^\top M_0^{-1}z+O_\sigma\left(\frac d{n^2}\sum_v d_v^2\right).
 \end{aligned}
$$
La tercera línea usa la expansión $e^r r-e^r+1=r^2/2+O(|r|^3)$.

Extendemos $\psi$ por cero a las caras originales. Al añadir peso uno en cada cara prescrita recuperamos las cargas originales. Como $\log\mu$ pertenece al espacio de filas de la matriz de incidencia original,
$$
 \sum_{T\in J}\psi_T\log u_T+\sum_{T\in\mathcal P}\log\mu_T
 =\sum_{T\in C}\mu_T\log\mu_T .
$$
Además, $\sum_{T\in J}(\psi_T-u_T)=\ell-|\mathcal P|$. Al sustituir obtenemos la identidad de [7, Proposición 8.1] con $-D(\psi\|u)$ en lugar del término cuadrático y su error en (36). Esto prueba el teorema. $\square$

Por ejemplo, prescribamos un solo triángulo en $K_n$ con todas las caras permitidas y $n\ge8$. El peso original es $1/(n-2)$. Por simetría los dos pesos residuales son $a$ en las caras que tocan los vértices prescritos y $b$ en las caras disjuntas de ellos. Una arista entre las dos partes y una arista exterior dan $(n-4)a=1$ y $3a+(n-5)b=1$. Por tanto,
$$
 (n-2)a-1=\frac2{n-4},\qquad (n-2)b-1=-\frac6{(n-4)(n-5)}.
$$
Las dos variaciones relativas tienen órdenes distintos incluso en el grafo completo. La fórmula (36) se refiere al óptimo fraccional. El artículo B [7, Sección 8] da una obstrucción a interpretar ese costo como el logaritmo de una probabilidad de completación entera.

## 9. Preguntas pendientes

Los dos cortes dejan abierto el problema para holguras fijas. Por ejemplo, en $\sigma=1/(2m)$ la construcción de cuatro partes da $R^*(\sigma)\le\sigma/(2+\sigma)$. El Teorema 1.2 determina su término de primer orden. Queda por determinar si esta construcción es extremal para esas holguras. Otra pregunta es si las cotas uniformes de los potenciales de la Proposición 8.1 valen en todo el interior de la mayor caja factible.

## Formalización

El [suplemento en Lean](https://github.com/jtraverso/dense-triangle-decompositions/tree/paper-d-v1.0/preprints/DEMAND/05_formalization) usa Lean 4.35.0-rc3 con Mathlib en `c55e6e786f49`. El punto de entrada es `PaperD.lean`. El Teorema 1.1 combina `best_explicit_box` y `best_explicit_lower` con `optimal_linear` y `ratio_at_one`. La comparación `crossover` da el punto de cruce. Los Teoremas 1.2 y 8.3 corresponden a `universal_half` y `packing_response`. Las cotas de demanda para el maximizador de entropía aparecen en `demand_optimum`.

La compilación abarcó los 263 módulos del proyecto. Comprobamos las dependencias axiomáticas de 807 declaraciones distintas, incluidos los 13 resultados consultados conjuntamente en `PaperD.lean`. Los únicos axiomas que aparecen en los informes son `propext`, `Classical.choice` y `Quot.sound`.

La demostración de `robust_rows` usa estimaciones finitas en lugar del argumento de subsucesiones de las Secciones 5–7. Para hacer explícita la uniformidad del Teorema 1.2, fijemos $0<c<1/2$. La declaración `effective_half` usa
$$
 \begin{aligned}
 \tau_0&=(1-2c)/7,\qquad \epsilon_0=10^{-18},\qquad d_0=\epsilon_0^{10}/1000,\\
 p_0&=\min\{d_0^2/1000,\tau_0/2\},\qquad e_0=p_0^2/20000,\\
 \theta_0&=\min\{\tau_0^2/64,e_0^3\tau_0/10^7\},\qquad
 \sigma_0(c)=\min\{e_0,\theta_0^{10}\tau_0/945\}.
 \end{aligned}
$$
Los dos términos del último mínimo imponen $\sigma\le e_0$ y $945\sigma\le\theta_0^{10}\tau_0$. En estas condiciones el argumento finito da radio $\sigma/(2+13\tau_0)$. Como $13c\tau_0<7\tau_0=1-2c$, este radio supera $c\sigma$. Las potencias sucesivas hacen que este umbral suficiente sea muy pequeño. El Teorema 1.1 da una cota para cada holgura fija sin estas restricciones.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

El autor usó ChatGPT y Codex (OpenAI) para explorar argumentos, comprobar cálculos, desarrollar la formalización en Lean y editar el manuscrito. Lean 4 y Mathlib se usaron para verificar las declaraciones del suplemento formal. Certo Math 0.41.0 [9] comprobó signos polinómicos. Dos cálculos en Python, uno por expansión directa y otro por interpolación racional, comprobaron los coeficientes de Bernstein de la Tabla 1. El autor también usó Claude (Anthropic) y Gemini (Google) para revisar los argumentos y la exposición. Ningún sistema de IA figura como autor. El autor asume la responsabilidad por los enunciados, las demostraciones y la exposición.

## Referencias

[1] M. Delcourt, T. Lesgourgues, and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. arXiv:2611.28360v1 (2026). <https://arxiv.org/abs/2611.28360v1>

[2] Q. Liu. *A sharp local criterion for fractional triangle decompositions*. Versión 1.1.0 (2026), Secciones 2 y 4. <https://doi.org/10.5281/zenodo.25658002>. Versión 1.3.0 (2026), Teorema 5. <https://doi.org/10.5281/zenodo.25820617>. [Manuscrito y código Lean](https://github.com/thriller1982/local-fractional-triangles/tree/4e93508780e9356197ac7c5c424119e911c99f4e).

[3] Q. Liu. *Fractional triangle decompositions of balanced tripartite graphs*. Versión 1.2.0 (2026). <https://doi.org/10.5281/zenodo.25654564>. [Manuscrito y código Lean](https://github.com/thriller1982/fractional-tripartite-triangles/tree/99ee6fcb5126121c02a39c4e3cf370cc9ad32986).

[4] H. Lee. *Toward a high-dimensional Dirac's theorem*. *SIAM Journal on Discrete Mathematics* **39** (2025), 657–680. <https://doi.org/10.1137/24M1659509>

[5] B. Bollobás and V. Nikiforov. *Books in graphs*. *European Journal of Combinatorics* **26** (2005), 259–270. <https://doi.org/10.1016/j.ejc.2004.01.007>

[6] J. P. Traverso Gianini. *Integral triangle decompositions in dense simplicial complexes*. Artículo A, [Preprint 1.0](https://github.com/jtraverso/dense-triangle-decompositions/blob/v1.0/preprints/INTEGRAL/01_manuscript/integral_en.pdf) (2026). <https://doi.org/10.5281/zenodo.24611003>

[7] J. P. Traverso Gianini. *Maximum-entropy enumeration of triangle decompositions in dense simplicial complexes*. Artículo B, [Preprint 1.0](https://github.com/jtraverso/dense-triangle-decompositions/blob/v1.0/preprints/ENTROPY/01_manuscript/entropy_en.pdf) (2026). <https://doi.org/10.5281/zenodo.24611007>

[8] J. P. Traverso Gianini. *The exact Steiner triple system codegree threshold and stability of the Lee obstruction*. Artículo C, Preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24788612> · [Formalización](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000080&version=1).

[9] J. P. Traverso Gianini. *Certo Math*. Versión 0.41.0 (2026). [Software y documentación](https://pypi.org/project/certo-math/0.41.0/).
