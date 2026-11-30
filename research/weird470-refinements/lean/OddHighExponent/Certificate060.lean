import OddHighExponent.Certificate059

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk480 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) (E (J 161 D) D)) (E (J 177 D) D)) D) D) (E (J 265 D) D)) D) D) D)) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 117 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 153 D) D)) D) (E (J 175 D) D)) D) D) (E (J 233 D) D)) (E (J 269 D) D)) D) D) (E (J 543 D) D)) D) D)) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 315 D) D)) (E (J 381 D) D)) D) D) (E (J 1367 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk480 : (State.search 84227 107520 41 3).Closed :=
  checkCertificate_sound cert_chunk480 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk481 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 119 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) (E (J 247 D) D)) (E (J 285 D) D)) D) D) (E (J 615 D) D)) D) D) D)) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) (E (J 281 D) D)) D) D) (E (J 471 D) D)) (E (J 635 D) D)) D) D)) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 273 D) D)) (E (J 303 D) D)) D) (E (J 407 D) D)) D) D) (E (J 989 D) D)) (E (J 2159 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk481 : (State.search 78793 100800 41 3).Closed :=
  checkCertificate_sound cert_chunk481 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk482 : Certificate := (P (P (P (P (P (P (P (S (State.search 2717 3360 37 4) chunk479) D) D) (E (P (P (P (P (S (State.search 84227 107520 41 3) chunk480) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 175 D) D)) D) D) (E (J 205 D) D)) D) (E (J 233 D) D)) D) D) (E (J 307 D) D)) (E (J 349 D) D)) D) (E (J 491 D) D)) D) D) (E (J 1689 D) D)) (E (J 22041 D) D))) D)) D) D) D)) (E (P (P (P (P (P (S (State.search 78793 100800 41 3) chunk481) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 283 D) D)) D) D) (E (J 367 D) D)) D) (E (J 471 D) D)) D) D) (E (J 913 D) D)) (E (J 1401 D) D)) D)) D)) D) D) (E (J 103 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 153 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 187 D) D)) D) D) (E (J 233 D) D)) (E (J 255 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 223 D) D)) D) (E (J 257 D) D)) D) D) (E (J 351 D) D)) (E (J 405 D) D)) D) (E (J 611 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 255 D) D)) D) (E (J 301 D) D)) D) D) (E (J 435 D) D)) (E (J 521 D) D)) D) (E (J 919 D) D)) D) D)) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P D (E (J 351 D) D)) D) D) (E (J 489 D) D)) D) (E (J 695 D) D)) D) D) (E (J 2427 D) D)) (E (J 31803 D) D))) D)) D) D) (E (J 85 (P (P (P (P D D) D) (E (J 2069 D) D)) D)) D)) D) (E (J 101 D) D)) (E (J 115 D) D)) D) (E (J 165 D) D)) D) D) (E (J 1039 D) D))) (E (J 31 (P D D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk482 : (State.search 2717 3360 23 4).Closed :=
  checkCertificate_sound cert_chunk482 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk483 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) (E (J 149 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 125 D) D)) (E (J 133 D) D)) D) D) (E (J 179 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 133 D) D)) D) D) (E (J 165 D) D)) (E (J 181 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 791 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk483 : (State.search 2431 3024 41 4).Closed :=
  checkCertificate_sound cert_chunk483 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk484 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 145 D) D)) D) D) (E (J 183 D) D)) (E (J 205 D) D)) D) D) (E (J 333 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 129 D) D)) D) (E (J 139 D) D)) D) D) (E (J 163 D) D)) (E (J 173 D) D)) D) (E (J 203 D) D)) D) D) (E (J 287 D) D)) (E (J 339 D) D)) D) D) (E (J 947 D) D)) D)) D)) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 199 D) D)) (E (J 215 D) D)) D) (E (J 261 D) D)) D) D) (E (J 421 D) D)) (E (J 545 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk484 : (State.search 89947 114912 41 3).Closed :=
  checkCertificate_sound cert_chunk484 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk485 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 99 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 187 D) D)) (E (J 201 D) D)) D) (E (J 241 D) D)) D) D) (E (J 369 D) D)) (E (J 463 D) D)) D) D) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 215 D) D)) D) (E (J 249 D) D)) D) D) (E (J 333 D) D)) (E (J 381 D) D)) D) (E (J 559 D) D)) D) D) (E (J 2927 D) D))) D)) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 285 D) D)) D) D) (E (J 371 D) D)) D) (E (J 479 D) D)) D) D) (E (J 943 D) D)) (E (J 1471 D) D)) D)) D)) (E (J 73 (P (P (P (P (P (P (P (P (P D D) (E (J 419 D) D)) D) D) (E (J 631 D) D)) D) (E (J 1021 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk485 : (State.search 75361 96768 41 3).Closed :=
  checkCertificate_sound cert_chunk485 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk486 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 125 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) (E (J 149 D) D)) D) D) (E (J 177 D) D)) (E (J 189 D) D)) D) (E (J 225 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) (E (J 211 D) D)) D) (E (J 257 D) D)) D) D) (E (J 411 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 207 D) D)) D) (E (J 235 D) D)) D) D) (E (J 311 D) D)) (E (J 353 D) D)) D) (E (J 501 D) D)) D) D) (E (J 1817 D) D)) (E (J 284977 D) D))) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P D (E (J 305 D) D)) D) D) (E (J 403 D) D)) D) (E (J 535 D) D)) D) D) (E (J 1185 D) D)) (E (J 2159 D) D)) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P D D) D) (E (J 745 D) D)) D) D) (E (J 1861 D) D)) D)) D)) (E (J 87 (P (P (P D D) D) (E (J 4311 D) D))) D)) D) (E (J 111 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk486 : (State.search 70499 90720 33 3).Closed :=
  checkCertificate_sound cert_chunk486 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk487 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (P D (E (J 47 D) D)) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E D D)) D) (E (J 53 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (P (S (State.search 3289 4032 31 4) chunk477) (E (S (State.search 95381 120960 31 3) chunk478) D)) D) D) (E (P (P D D) D) D))) D) (E (P (S (State.search 2717 3360 23 4) chunk482) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 141 D) D)) D)) D) D) (E (J 31 (P (P D D) D)) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2431 3024 41 4) chunk483) D) (E (P (S (State.search 89947 114912 41 3) chunk484) D) D)) D) D) (E (P (P (P (P (S (State.search 75361 96768 41 3) chunk485) D) (E (J 89 (P (P (P D D) D) D)) D)) D) D) D)) (E (P (S (State.search 70499 90720 33 3) chunk486) (E (J 265 D) D)) (E (P D (E (J 383 D) D)) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 75 (P (P (P (P D (E (J 791 D) D)) D) (E (J 1515 D) D)) D)) D)) (E (J 77 (P (P (P (P D D) (E (J 1133 D) D)) D) (E (J 3575 D) D))) D)) D) (E (J 81 (P (P D D) (E (J 18719 D) D))) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) (E (J 121 D) D)) D) D) (E (J 171 D) D)) D) (E (J 257 D) D)) (E (J 363 D) D)) D) (E (J 5665 D) D))) (E (J 39 D) D))) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 301 D) D)) D) D) (E (J 539 D) D)) (E (J 765 D) D)) D) D)) (E (J 63 D) D))) (E (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 2033 D) D)) D)) D) D) (E (J 41 D) D)) D) (E (J 65 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk487 : (State.search 143 168 17 5).Closed :=
  checkCertificate_sound cert_chunk487 _ (by decide +kernel)

end OddHighExponent
