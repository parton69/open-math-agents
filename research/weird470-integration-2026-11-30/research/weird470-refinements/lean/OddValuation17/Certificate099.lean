import OddValuation17.Certificate098

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk792 : Certificate := (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (P D D) D))) (E (P D (E (P (P D (E (J 61 D) D)) D) D)) D))) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (P (P D (E (J 71 D) D)) D) D))) (E (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) (E (J 77 D) D))) D) (E (J 87 D) (E (J 91 D) D))) (E (P (P (P (P D D) (E (J 77 D) D)) D) (E (J 91 D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 73 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk792 : (State.search 931 1140 37 4).Closed :=
  checkCertificate_sound cert_chunk792 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk793 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) (E (J 111 D) D))) D) (E (P (P (P (P D D) D) (E (J 113 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 121 D) (E (J 127 D) D))) D) (E (J 157 D) (E (J 173 D) D))) (E (P (P (P (P (P D D) D) (E (J 129 D) D)) D) (E (J 173 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) (E (J 191 D) D))) D) (E (J 267 D) (E (J 309 D) D))) (E (J 377 D) (E (J 485 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) (E (J 201 D) D)) D) (E (J 329 D) D)) (E (J 517 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk793 : (State.search 28861 36480 37 3).Closed :=
  checkCertificate_sound cert_chunk793 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk794 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 139 D) (E (J 147 D) D))) D) (E (P (P (P (P D D) D) (E (J 149 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) (E (J 177 D) D))) D) (E (J 239 D) (E (J 275 D) D))) (E (P (P (P (P (P (P D (E (J 127 D) D)) D) D) (E (J 181 D) D)) D) (E (J 279 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk794 : (State.search 26999 34200 41 3).Closed :=
  checkCertificate_sound cert_chunk794 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk795 : Certificate := (P (P (P (P (P (S (State.search 26999 34200 41 3) chunk794) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 129 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 283 D) (E (J 323 D) D))) D) (E (J 625 D) (E (J 933 D) D))) (E (J 2039 D) D))) (E (J 41 (P (P (P (P (P (P (P (P D D) D) (E (J 193 D) D)) D) D) (E (J 353 D) D)) D) (E (J 1127 D) D))) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 143 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 213 D) D)) D) D) (E (J 307 D) D)) (E (J 369 D) D)) D) D) (E (J 1225 D) (E (J 2145 D) D))) D)) (E (J 53 (P (P (P (P (P (P D D) D) (E (J 447 D) D)) (E (J 591 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk795 : (State.search 26999 34200 31 3).Closed :=
  checkCertificate_sound cert_chunk795 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk796 : Certificate := (P (P (P (P (S (State.search 931 1140 37 4) chunk792) D) D) (E (P (P (S (State.search 28861 36480 37 3) chunk793) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 79 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) D) (E (J 119 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 103 D) D)) D) D) (E (J 137 D) D)) D) (E (J 187 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) D) (E (J 141 D) D)) D) D) (E (J 213 D) D)) D) (E (J 363 D) D)) (E (J 611 D) D)) D) D)) D) D) D))) (E (S (State.search 26999 34200 31 3) chunk795) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 95 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 201 D) D)) D) (E (J 331 D) D)) D)) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 419 D) D)) D) (E (J 2223 D) D))) D)) D) D) (E (J 53 (P (P (P (P (P (P (P D (E (J 281 D) D)) D) D) (E (J 477 D) D)) (E (J 643 D) D)) D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk796 : (State.search 931 1140 29 4).Closed :=
  checkCertificate_sound cert_chunk796 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk797 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 131 D) D)) (E (J 141 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 (P D D)) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 149 D) D)) D) D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) (E (J 351 D) D)) D) D) (E (P (P (P D (E (J 415 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk797 : (State.search 21413 27360 47 3).Closed :=
  checkCertificate_sound cert_chunk797 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk798 : Certificate := (P (P (P (S (State.search 21413 27360 47 3) chunk797) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 167 D) D)) (E (J 177 D) D)) D) (E (J 209 D) D)) D) D) (E (J 299 D) D)) (E (J 357 D) D)) D) D) (E (J 1091 D) D)) D)) (E (J 51 (P (P D D) (E (J 2575 D) D))) D))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 153 D) D)) D) (E (J 169 D) D)) D) D) (E (J 203 D) D)) (E (J 221 D) D)) D) (E (J 271 D) D)) D) D) (E (J 445 D) D)) (E (J 589 D) D)) D) D)) (E (J 55 (P D D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk798 : (State.search 21413 27360 41 3).Closed :=
  checkCertificate_sound cert_chunk798 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk799 : Certificate := (P (P (P (P (P (S (State.search 21413 27360 41 3) chunk798) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 165 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 209 D) D)) D) D) (E (J 253 D) D)) D) (E (J 297 D) D)) D) D) (E (J 429 D) D)) (E (J 513 D) D)) D) (E (J 897 D) D)) D) D)) (E (J 65 D) D))) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 205 D) D)) D) (E (J 211 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) D) D) (E (J 271 D) D)) (E (J 279 D) D)) D) D) (E (J 307 D) D)) D) (E (J 333 D) D)) D) D) D) D) D) D) (E (J 489 D) D)) D) (E (J 581 D) D)) (E (J 645 D) D)) D) (E (J 841 D) D)) (E (J 1003 D) D)) D) (E (J 1685 D) D)) D) D)) (E (J 101 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk799 : (State.search 21413 27360 31 3).Closed :=
  checkCertificate_sound cert_chunk799 _ (by decide +kernel)

end OddValuation17
