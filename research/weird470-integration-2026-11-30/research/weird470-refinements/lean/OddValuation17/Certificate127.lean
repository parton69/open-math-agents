import OddValuation17.Certificate126

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1016 : Certificate := (P (P (P (S (State.search 4085 5280 73 3) chunk1015) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) (E (J 287 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) D) D) D) (E (J 195 D) D)) D) D) (E (J 233 D) D)) D) (E (J 271 D) D)) D) D) (E (J 375 D) D)) (E (J 439 D) (E (J 481 D) D))) D) (E (P (P (P D (E (J 409 D) D)) (E (J 485 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1016 : (State.search 4085 5280 67 3).Closed :=
  checkCertificate_sound cert_chunk1016 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1017 : Certificate := (P (P (P (P (S (State.search 4085 5280 67 3) chunk1016) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 351 D) D)) D) (E (J 447 D) D)) D) D) (E (J 825 D) (E (J 973 D) D))) (E (J 1203 D) (E (J 1573 D) D))) D) (E (J 475255 D) D))) (E (J 67 (P (P (P (P (P D D) D) (E (J 1055 D) D)) (E (J 1765 D) D)) D)) D))) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 249 D) D)) D) D) D) (E (J 323 D) D)) D) D) (E (J 435 D) D)) D) (E (J 591 D) D)) D) D) (E (J 1503 D) (E (J 2083 D) D))) (E (J 3517 D) (E (J 11267 D) D)))) (E (J 69 (P (P (P (P (P D (E (J 709 D) D)) D) D) (E (J 2613 D) D)) (E (J 525067 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1017 : (State.search 4085 5280 59 3).Closed :=
  checkCertificate_sound cert_chunk1017 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1018 : Certificate := (P (P (P (P (P (P (S (State.search 4085 5280 59 3) chunk1017) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) D) (E (J 173 D) D)) (E (J 175 D) D)) D) D) D) D) (E (J 191 D) D)) (E (J 195 D) D)) D) D) (E (J 209 D) D)) D) (E (J 219 D) D)) D) D) D) D) D) D) (E (J 279 D) D)) D) (E (J 307 D) D)) (E (J 323 D) D)) D) (E (J 367 D) D)) (E (J 395 D) D)) D) (E (J 469 D) D)) D) D) D) (E (J 825 D) D)) D) D) (E (J 2443 D) D)) D)) (E (J 81 (P (P D D) (E (J 16655 D) D))) D))) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 201 D) D)) D) (E (J 205 D) D)) (E (J 207 D) D)) D) D) D) D) (E (J 221 D) D)) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 247 D) D)) D) (E (J 255 D) D)) D) D) (E (J 271 D) D)) D) D) (E (J 291 D) D)) (E (J 299 D) D)) D) D) D) D) (E (J 349 D) D)) (E (J 363 D) D)) D) D) (E (J 413 D) D)) D) (E (J 457 D) D)) D) D) D) D) D) D) (E (J 823 D) D)) D) (E (J 1121 D) D)) (E (J 1385 D) D)) D) (E (J 2759 D) D)) (E (J 5813 D) D))) (E (J 103 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1018 : (State.search 4085 5280 47 3).Closed :=
  checkCertificate_sound cert_chunk1018 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1019 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 201 D) D)) D) (E (J 229 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 217 D) D)) D) (E (J 251 D) D)) D) D) (E (J 337 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 265 D) D)) D) (E (J 317 D) D)) D) D) (E (J 469 D) D)) (E (J 571 D) D)) D) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P D D) D) (E (J 431 D) D)) D) (E (J 585 D) D)) D) D) (E (J 1463 D) D)) (E (J 3305 D) D))) D)) (E (J 71 (P (P (P (P (P (P (P (P (P D (E (J 389 D) D)) D) D) (E (J 565 D) D)) D) (E (J 859 D) D)) D) D) (E (J 7323 D) D))) D)) D) D) (E (J 83 (P (P (P (P D D) (E (J 1461 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1019 : (State.search 175655 227160 53 3).Closed :=
  checkCertificate_sound cert_chunk1019 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1020 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 147 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 185 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 227 D) D)) D) (E (J 263 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1020 : (State.search 3895 5040 73 3).Closed :=
  checkCertificate_sound cert_chunk1020 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1021 : Certificate := (P (P (P (S (State.search 3895 5040 73 3) chunk1020) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) (E (J 421 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 387 D) D)) D) D) (E (J 645 D) D)) (E (J 855 D) (E (J 1027 D) D))) D) (E (P (P (P D (E (J 751 D) D)) (E (J 1053 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1021 : (State.search 3895 5040 67 3).Closed :=
  checkCertificate_sound cert_chunk1021 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1022 : Certificate := (P (P (P (P (S (State.search 3895 5040 67 3) chunk1021) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 155 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 203 D) D)) D) (E (J 217 (P D D)) D)) (E (J 227 D) D)) D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 289 D) D)) D) D) D) (E (J 393 D) D)) D) D) (E (J 577 D) D)) D) (E (J 885 D) D)) D) D) (E (J 9661 D) D))) (E (J 73 (P (P (P D (E (J 1155 D) D)) D) D)) D))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 343 D) D)) D) D) D) (E (J 503 D) D)) D) D) (E (J 843 D) D)) D) (E (J 1713 D) D)) D)) (E (J 77 (P (P D D) (E (J 3319 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1022 : (State.search 3895 5040 59 3).Closed :=
  checkCertificate_sound cert_chunk1022 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1023 : Certificate := (P (P (P (P (P (P (S (State.search 3895 5040 59 3) chunk1022) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 243 D) D)) (E (J 249 D) D)) D) D) (E (J 271 D) D)) D) (E (J 291 D) D)) D) D) D) D) D) D) (E (J 405 D) D)) D) (E (J 465 D) D)) (E (J 505 D) D)) D) (E (J 619 D) D)) (E (J 701 D) D)) D) (E (J 979 D) D)) D) D) D) (E (J 9593 D) D))) (E (J 91 D) D))) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 225 D) D)) D) D) D) D) D) (E (J 239 D) D)) D) D) D) D) D) (E (J 255 D) D)) (E (J 259 D) D)) D) (E (J 267 D) D)) (E (J 271 D) D)) D) D) D) D) (E (J 293 D) D)) (E (J 299 D) D)) D) D) (E (J 317 D) D)) D) D) (E (J 339 D) D)) D) (E (J 357 D) D)) D) D) (E (J 389 D) D)) D) D) (E (J 431 D) D)) (E (J 449 D) D)) D) D) D) D) (E (J 571 D) D)) (E (J 607 D) D)) D) D) (E (J 761 D) D)) D) (E (J 931 D) D)) D) D) D) D) D) D) (E (J 9465 D) D))) (E (J 117 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1023 : (State.search 3895 5040 47 3).Closed :=
  checkCertificate_sound cert_chunk1023 _ (by decide +kernel)

end OddValuation17
