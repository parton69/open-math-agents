import OddHighExponent.Certificate007

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk64 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 39 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 125 D) D)) (E (J 173 D) D)) D) D) D)) D) (E (P (P D (E (J 25 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 93 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 103 D) D)) D) (E (J 139 D) D)) D) D) (E (J 481 D) D))) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 121 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 247 D) D)) D) (E (J 475 D) D)) (E (J 1009 D) D))) (E (J 43 D) D))) (E (P (P (P D (E (J 31 D) D)) D) (E (J 45 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk64 : (State.search 16807 19608 17 4).Closed :=
  checkCertificate_sound cert_chunk64 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk65 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 101 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 151 D) D)) D) (E (J 213 D) D)) (E (J 279 D) D)) D) (E (J 985 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 223 D) D)) D) (E (J 393 D) D)) (E (J 697 D) D)) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 305 D) D)) (E (J 345 D) D)) D) (E (J 485 D) D)) D) D) (E (J 1635 D) D)) (E (J 15339 D) D))) (E (J 65 D) D))) D) (E (J 121 D) (E (J 179 D) D))) (E (J 439 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk65 : (State.search 218491 274512 17 3).Closed :=
  checkCertificate_sound cert_chunk65 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk66 : Certificate := (E (P (P (P (P (S (State.search 16807 19608 17 4) chunk64) D) (E (J 15 (S (State.search 218491 274512 17 3) chunk65)) (E (J 17 (P (P (P (P (P D D) D) (E (J 87 D) D)) D) (E (J 375 D) D))) D))) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 85 D) D)) (E (J 91 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) D) (E (J 137 D) D)) (E (J 149 D) D)) D) D) (E (J 205 D) D)) D) D) (E (J 401 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) (E (J 161 D) D)) (E (J 177 D) D)) D) D) (E (J 267 D) D)) D) D) (E (J 725 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) D) D) (E (J 277 D) D)) (E (J 327 D) D)) D) D) (E (J 855 D) D)) D)) D)) D) D) (E (J 67 (P (P (P (P D D) (E (J 851 D) D)) (E (J 1259 D) D)) D)) D)) (E (J 77 D) D)) D) D) (E (J 251 D) (E (J 461 D) D))) D)) (E (J 25 (P (P (P D (E (J 137 D) D)) (E (J 195 D) D)) D)) (E (J 25 D) D)))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 125 D) D)) (E (J 173 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 93 D) D)) D)) D) D) (E (J 29 (P (P (P D D) D) (E (J 483 D) D))) D)) D) (E (J 39 D) D)) D)) D) (E (J 15 (P (P (P (P (P (P (P (P (P D D) (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 121 D) D)) (E (J 439 D) D))) (E (J 17 D) D))) (E (J 19 (P (P (P (P (P (P (P (P D D) D) (E (J 67 D) D)) (E (J 77 D) D)) D) D) (E (J 251 D) D)) D)) (E (J 25 D) D))) D) (E (P (P (P (P D D) (E (J 15 (P (P D (E (J 121 D) D)) (E (J 439 D) D))) D)) (E (J 19 D) D)) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk66 : (State.power 1 1 7 5 4).Closed :=
  checkCertificate_sound cert_chunk66 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk67 : Certificate := (E (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 35 D) (E (J 37 D) (E (J 37 D) D)))) (E (P (P D D) (E (J 37 D) (E (J 37 D) D))) (E (P (P D D) (E (J 37 D) D)) D)))) D) D) (E (P (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (P (P D D) (E (J 39 D) D)) D))) D) D) (E (P (P (P (P D (E D D)) (E (P (P D D) (E (J 37 D) D)) D)) D) D) D)))) D) (S (State.power 49 57 19 1 3) chunk29)) (S (State.power 49 57 17 1 3) chunk32)) D) (E (J 15 (P (P (P (S (State.search 637 798 23 3) chunk34) D) (S (State.power 637 798 19 1 2) chunk35)) (S (State.power 637 798 17 1 2) chunk36))) (E (J 17 (S (State.search 8281 10431 19 3) chunk38)) (E (J 17 (P (P (S (State.search 107653 135660 23 3) chunk39) D) (E (J 193 D) (E (J 395 D) D)))) (E (J 17 (P (P (P (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) (E (J 71 D) D)) D) (E (J 193 D) D))) (E (J 17 D) D)))))) (E (J 19 (P (S (State.search 539 684 23 3) chunk42) D)) (S (State.power 49 57 11 2 3) chunk46))) D) (E (P (P (P (P (S (State.search 343 400 17 4) chunk49) D) (S (State.power 343 400 13 1 3) chunk53)) (E (J 19 (P (P (P (P (S (State.search 3773 4800 29 3) chunk55) D) D) (E (J 227 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 889 D) D)) D) D) D) D) D) D) (E (J 1031 D) D)) D) D) D) D) (E (J 1177 D) D)) (E (J 1213 D) D)) D) (E (J 1293 D) D)) D) D) (E (J 1441 D) D)) (E (J 1501 D) D)) D) D) (E (J 1717 D) D)) D) D) (E (J 2025 D) D)) D) D) (E (J 2495 D) D)) D) D) D) D) (E (J 4233 D) D)) (E (J 4959 D) D)) D) D) (E (J 10601 D) D)) D) (E (J 50817 D) D))) (E (J 389 D) (E (J 401 D) D)))) D)) (S (State.power 343 400 11 2 3) chunk57))) D) (E (P (P (S (State.search 2401 2801 13 4) chunk61) (S (State.power 2401 2801 11 1 3) chunk63)) D) (S (State.power 1 1 7 5 4) chunk66))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk67 : (State.power 1 1 7 2 4).Closed :=
  checkCertificate_sound cert_chunk67 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk68 : Certificate := (E (P (P (P (P (P D D) (E (P (P (P D (E (J 45 D) (E (J 47 D) (E (J 47 D) D)))) (E (J 47 D) (E (J 49 D) (E (J 49 D) D)))) D) (E (P (P (P D (E (J 47 D) (E (J 49 D) D))) (E (J 49 D) (E (J 51 D) D))) D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (J 59 D) (E (J 61 D) (E (J 61 D) D)))) (E (J 63 D) (E (J 67 D) (E (J 67 D) D)))) D) (E (J 77 D) (E (J 81 D) (E (J 81 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) (E (J 57 D) D))) D) (E (J 63 D) (E (J 65 D) D))) (E (J 67 D) (E (J 71 D) D))) D) (E (J 83 D) (E (J 87 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) (E (J 83 D) D)) D) D) D)))) (E (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) (E (P (P (P (P D D) (E (J 47 D) (E (J 49 D) D))) (E (J 51 D) (E (J 53 D) D))) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) (E (J 59 D) D))) D) (E (J 63 D) (E (J 65 D) D))) (E (J 69 D) (E (J 71 D) D))) D) (E (J 83 D) (E (J 89 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) D))) (E (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 47 (P D D)) D)) (E (J 51 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) (E (J 83 D) D)) D) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk68 : (State.power 5 6 29 1 3).Closed :=
  checkCertificate_sound cert_chunk68 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk69 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 53 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (P (P (P D D) (E (J 55 D) (E (J 55 D) D))) D) (E (P (P (P D D) (E (J 55 D) D)) D) D)))) (E (P (P (P (P (P D D) D) (E (J 57 D) (E (J 57 D) (E (J 57 D) D)))) D) (E (J 63 D) (E (J 65 D) (E (J 65 D) D)))) (E (P (P (P (P (P D D) D) (E (J 59 D) (E (J 59 D) D))) D) (E (J 65 D) (E (J 67 D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 65 D) D)) D)))) D) (E (P (P (P (P (P (P (P (P D (E (J 57 D) (E (J 57 (P D (E D D))) (E (J 59 D) D)))) D) D) (E (J 65 D) (E (J 67 D) (E (J 67 D) D)))) D) (E (J 75 D) (E (J 79 D) (E (J 79 D) D)))) (E (J 83 D) (E (J 87 D) (E (J 87 D) D)))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 83 D) D))) (E (J 87 D) (E (J 93 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 87 D) D)) D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 81 D) (E (J 83 D) (E (J 83 D) D)))) D) D) (E (J 99 D) (E (J 105 D) (E (J 105 D) D)))) D) (E (J 123 D) (E (J 133 D) (E (J 133 D) D)))) (E (J 143 D) (E (J 157 D) (E (J 157 D) D)))) D) (E (J 227 D) (E (J 271 D) (E (J 273 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 73 D) D))) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 87 D) (E (J 91 D) D))) D) D) (E (J 111 D) (E (J 117 D) D))) D) (E (J 141 D) (E (J 153 D) D))) (E (J 167 D) (E (J 185 D) D))) D) (E (J 295 D) (E (J 375 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 169 D) D)) D) (E (J 299 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk69 : (State.search 115 144 31 3).Closed :=
  checkCertificate_sound cert_chunk69 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk70 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (J 59 D) (E (J 61 D) D))) D) (E (P (P (P (P D D) D) (E (J 61 D) D)) D) D))) (E (P (P (P (P (P (P D (E (J 55 D) (E (J 55 D) D))) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (J 71 D) (E (J 75 D) D))) (E (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) D) (E (J 87 D) (E (J 93 D) D))) (E (J 97 D) (E (J 103 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 105 D) D)) D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 77 D) (E (J 79 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 121 D) (E (J 129 D) D))) D) (E (J 159 D) (E (J 175 D) D))) (E (J 193 D) (E (J 219 D) D))) D) (E (J 387 (P D (E D D))) (E (J 537 D) D))) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) (E (J 191 D) D)) (E (J 241 D) D)) D) (E (J 637 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk70 : (State.search 2645 3318 31 3).Closed :=
  checkCertificate_sound cert_chunk70 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk71 : Certificate := (E (P (P (P (S (State.search 2645 3318 31 3) chunk70) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 75 D) D))) (E (J 75 D) (E (J 77 D) D))) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 95 D) D))) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 119 D) (E (J 123 D) D))) D) D) (E (J 165 D) (E (J 179 D) D))) D) (E (J 243 D) (E (J 279 D) D))) (E (J 333 D) (E (J 415 D) D))) D) (E (J 2373 D) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 205 D) D)) D) (E (J 339 D) D)) (E (J 543 D) D)) D)) (E (J 37 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 123 D) D)) D) (E (J 161 D) D)) (E (J 197 D) D)) D) (E (J 401 D) D)) D)) (E (J 35 D) D))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 167 D) D)) D) (E (J 249 D) D)) (E (J 343 D) D)) D) (E (J 2919 D) D))) (E (J 37 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 33 (P (P D (E (J 401 D) D)) D)) D)) (E (J 35 (P D (E (J 2949 D) D))) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk71 : (State.power 5 6 23 2 3).Closed :=
  checkCertificate_sound cert_chunk71 _ (by decide +kernel)

end OddHighExponent
