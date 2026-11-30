import OddHighExponent.Certificate042

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk344 : Certificate := (P (P (P (S (State.search 49 57 17 5) chunk325) D) (E (J 15 (P (P (P (S (State.search 637 798 23 4) chunk335) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 445 D) D)) D) (E (J 521 D) D)) (E (J 571 D) D)) D) (E (J 719 D) D)) (E (J 833 D) D)) D) (E (J 1259 D) D)) D) D) D)) (E (J 117 D) (E (J 119 D) D)))) (E (J 191 D) (E (J 519 D) (E (J 577 D) D))))) (E (J 17 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 77 D) D)) D) D)) (E (P (P (P (P D D) (E (J 83 D) D)) D) (E (J 101 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 107 D) D)) D) (E (J 137 D) D)) (E (J 163 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P D (E (J 155 D) D)) D) D) (E (J 245 D) D)) D) (E (J 469 D) D)) (E (J 981 D) D))) D)) (E (J 43 (P (P (P (P (P D (E (J 233 D) D)) D) D) (E (J 523 D) D)) D)) D)) D) D) (E (J 69 D) (E (J 79 D) D))) D) (E (J 179 D) (E (J 339 D) D)))) (E (J 17 (P (P (P (P D D) (E (J 71 D) D)) D) (E (J 193 D) D))) D)))) (E (J 19 (P (P (P (P (P (P (P (P (S (State.search 539 684 37 4) chunk343) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 173 D) D)) D) (E (J 195 D) D)) D) D) (E (J 243 D) D)) (E (J 269 D) D)) D) (E (J 347 D) D)) D) D) (E (J 697 D) D)) (E (J 1129 D) D)) D)) (E (J 59 D) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 187 D) D)) D) D) D) (E (J 227 D) D)) D) D) (E (J 279 D) D)) D) (E (J 337 D) D)) D) D) (E (J 515 D) D)) (E (J 643 D) D)) D) (E (J 1381 D) D)) D)) (E (J 67 D) D))) D) D) (E (J 143 D) (E (J 195 D) D))) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (J 51 (P D (E (J 4741 D) D))) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) (E (J 97 D) D)) (E (J 123 D) D)) D) D)) (E (J 23 (P (P (P D (E (J 135 D) D)) D) D)) (E (J 23 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk344 : (State.search 49 57 11 5).Closed :=
  checkCertificate_sound cert_chunk344 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk345 : Certificate := (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 99 D) D)) (E (J 113 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 55 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 95 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 127 D) D)) (E (J 149 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) D) (E (J 141 D) D)) D) D) (E (J 213 D) D)) D) (E (J 363 D) D)) (E (J 609 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk345 : (State.search 7889 9600 29 4).Closed :=
  checkCertificate_sound cert_chunk345 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk346 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 61 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 111 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 65 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 145 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 261 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) (E (J 179 D) D)) D) D) (E (J 313 D) D)) D) (E (J 801 D) D)) (E (J 7133 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk346 : (State.search 6517 8000 31 4).Closed :=
  checkCertificate_sound cert_chunk346 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk347 : Certificate := (P (P (P (P (S (State.search 6517 8000 31 4) chunk346) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 71 D) D)) (E (J 75 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) D) (E (J 141 D) D)) D) D) (E (J 211 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 277 D) D)) D) (E (J 599 D) D)) D)) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 295 D) D)) D) D) (E (J 969 D) D)) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P D (E (J 293 D) D)) (E (J 331 D) D)) D) (E (J 457 D) D)) D) D) (E (J 1343 D) D)) (E (J 5067 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 141 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 217 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P D D) (E (J 237 D) D)) D) D) (E (J 359 D) D)) (E (J 447 D) D)) D) D) (E (J 2861 D) D))) D)) D) (E (J 57 (P (P (P (P (P (P (P D (E (J 321 D) D)) D) (E (J 437 D) D)) D) D) (E (J 1183 D) D)) (E (J 3351 D) D))) D)) (E (J 61 (P (P (P (P (P (P D (E (J 417 D) D)) (E (J 497 D) D)) D) (E (J 845 D) D)) D) D)) D)) D) (E (J 73 (P D D)) D)) D) D) (E (J 119 D) D)) (E (J 159 D) D)) D) D) (E (J 25 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk347 : (State.search 6517 8000 23 4).Closed :=
  checkCertificate_sound cert_chunk347 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk348 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 71 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 115 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 67 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 165 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) (E (J 135 D) D)) D) D) (E (J 201 D) D)) D) (E (J 329 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 1001 D) D)) D) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 213 D) D)) (E (J 241 D) D)) D) D) (E (J 443 D) D)) D) D)) D)) D) (E (J 53 (P (P (P (P (P (P (P (P (P D (E (J 227 D) D)) D) (E (J 281 D) D)) D) D) (E (J 473 D) D)) (E (J 639 D) D)) D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk348 : (State.search 5831 7200 31 4).Closed :=
  checkCertificate_sound cert_chunk348 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk349 : Certificate := (P (P (P (P (P (P (S (State.search 5831 7200 31 4) chunk348) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 101 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 317 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) D) D) (E (J 275 D) D)) (E (J 323 D) D)) D) D) (E (J 829 D) D)) D)) D)) (E (J 51 (P (P (P (P (P (P (P (P (P D D) (E (J 251 D) D)) D) D) (E (J 395 D) D)) (E (J 503 D) D)) D) D) (E (J 10169 D) D))) D)) D) (E (J 61 (P (P (P (P (P (P D (E (J 383 D) D)) (E (J 447 D) D)) D) (E (J 711 D) D)) D) D)) D)) D) D) (E (J 89 D) D)) D)) D) D) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 383 D) D)) D) D) (E (J 859 D) D)) D)) D) D) (E (J 63 (P (P (P D D) (E (J 1383 D) D)) D)) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 131 D) D)) D) D) (E (J 401 D) D)) (E (J 3043 D) D))) (E (J 29 D) D))) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 223 D) D)) D) (E (J 397 D) D)) (E (J 713 D) D)) D)) (E (J 43 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk349 : (State.search 5831 7200 19 4).Closed :=
  checkCertificate_sound cert_chunk349 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk350 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 303 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 527 D) D)) (E (J 739 D) D)) D) D) D)) D) D) (E (J 61 (P D D)) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 57 (P (P (P D D) (E (J 1265 D) D)) (E (J 4111 D) D))) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 9605 D) D)) D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 141 D) D)) D) (E (J 195 D) D)) (E (J 249 D) D)) D) (E (J 701 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 203 D) D)) D) (E (J 337 D) D)) (E (J 541 D) D)) D)) D)) D) D) (E (J 57 (P (P (P (P (P D (E (J 405 D) D)) D) D) (E (J 979 D) D)) (E (J 2111 D) D))) (E (J 63 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk350 : (State.search 4459 5600 23 4).Closed :=
  checkCertificate_sound cert_chunk350 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk351 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 47 D) D)) D)) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (S (State.search 7889 9600 29 4) chunk345) D) D) D)) D) (E (P (S (State.search 6517 8000 23 4) chunk347) D) (E (P (P (P D D) (E (J 25 (P D D)) D)) D) D))) (E (S (State.search 5831 7200 19 4) chunk349) (E (P (P (P (P D D) (E (J 31 D) D)) D) (E (J 43 D) D)) D))) D) (E (J 15 (P (P (P (S (State.search 4459 5600 23 4) chunk350) D) (E (J 115 D) (E (J 167 D) D))) (E (J 371 D) D))) (E (J 17 (P (P (P (P (P (P D (E (J 47 D) D)) D) D) (E (J 83 D) D)) D) (E (J 325 D) D))) (E (J 17 D) D)))) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 345 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 559 D) D)) D)) D)) D) (E (J 47 (P (P (P (P (P (P (P (P D D) (E (J 249 D) D)) (E (J 287 D) D)) D) D) (E (J 633 D) D)) D) D)) D)) D) D) (E (J 65 D) D)) (E (J 75 D) D)) D) D) (E (J 227 D) (E (J 389 D) D))) D)) (E (J 23 (P (P (P (P D (E (J 129 D) D)) (E (J 181 D) D)) D) D)) (E (J 25 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk351 : (State.search 343 400 11 5).Closed :=
  checkCertificate_sound cert_chunk351 _ (by decide +kernel)

end OddHighExponent
