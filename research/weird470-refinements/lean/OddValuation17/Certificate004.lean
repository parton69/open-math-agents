import OddValuation17.Certificate003

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk32 : Certificate := (E (P (P (S (State.search 199927 247528 19 3) chunk31) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) (E (J 229 D) D)) D) D) (E (J 299 D) D)) (E (J 337 D) D)) D) (E (J 467 D) D)) D) D) (E (J 1445 D) D)) (E (J 6889 D) D))) (E (J 71 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 63 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) (E (J 117 D) D)) (E (J 133 D) D)) D) (E (J 205 D) D)) D) D)) D)) D) (E (J 43 (P (P (P (P D D) D) (E (J 567 D) D)) D)) D)) (E (J 57 D) (E (J 71 D) D))) D) (E (P (P (P D (E (J 43 D) D)) (E (J 57 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk32 : (State.power 7 8 13 4 3).Closed :=
  checkCertificate_sound cert_chunk32 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk33 : Certificate := (P (P (P (P (P (P D (E (P D D) (E (P D D) (E (P D D) (E (P D D) D))))) D) (S (State.power 7 8 19 1 3) chunk12)) (E (P (P (S (State.search 119 144 23 3) chunk13) D) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 45 D) (E (J 45 D) D)))) (E (J 45 D) (E (J 47 D) (E (J 47 D) D)))) D) (E (J 53 D) (E (J 55 D) (E (J 55 D) (E (J 55 D) D))))) D) D) (E (J 71 D) (E (J 77 D) (E (J 77 D) (E (J 77 D) D))))) (E (J 85 D) (E (J 93 D) (E (J 93 D) (E (J 93 D) D))))) D) D) (E (J 319 D) (E (J 751 D) (E (J 799 D) (E (J 801 D) D)))))) (S (State.power 119 144 19 2 2) chunk14))) (S (State.power 7 8 17 2 3) chunk17))) D) (E (P (P (S (State.search 91 112 19 3) chunk21) (S (State.power 91 112 17 1 2) chunk23)) D) (E (P (P (P (P (P (P (P (S (State.search 1183 1464 29 3) chunk24) D) D) (S (State.power 1183 1464 23 1 2) chunk25)) D) (S (State.power 1183 1464 19 1 2) chunk26)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) (E (J 117 D) D))) D) (E (J 121 D) (E (J 121 D) D))) (E (J 123 D) (E (J 125 D) D))) D) (E (J 129 D) (E (J 131 D) D))) (E (J 131 D) (E (J 133 D) D))) D) (E (J 139 D) (E (J 141 D) D))) D) D) D) (E (J 159 D) (E (J 163 D) D))) D) D) (E (J 183 D) (E (J 189 D) D))) D) (E (J 207 D) (E (J 213 D) D))) D) D) (E (J 263 D) (E (J 277 D) D))) (E (J 293 D) (E (J 309 D) D))) D) (E (J 385 D) (E (J 421 D) D))) D) D) (E (J 873 D) (E (J 1135 D) D))) (E (J 1673 D) (E (J 3171 D) D))) D)) (S (State.power 1183 1464 17 2 2) chunk27))) D) (E (P (P (S (State.search 15379 19040 19 3) chunk29) (S (State.power 15379 19040 17 1 2) chunk30)) D) (S (State.power 7 8 13 4 3) chunk32)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk33 : (State.search 7 8 13 4).Closed :=
  checkCertificate_sound cert_chunk33 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk34 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) (E (J 61 D) D)))) D) D) (E (J 69 D) (E (J 71 D) (E (J 71 D) D)))) D) (E (J 81 D) (E (J 83 D) (E (J 83 D) D)))) (E (J 89 D) (E (J 93 D) (E (J 93 D) D)))) D) (E (J 115 D) (E (J 125 D) (E (J 125 D) (E (J 125 D) D))))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) D) (E (J 87 D) (E (J 91 D) D))) (E (J 97 D) (E (J 103 D) D))) D) (E (J 129 D) (E (J 143 D) (E (J 143 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) (E (J 103 D) D))) D) (E (J 129 D) (E (J 143 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk34 : (State.power 77 96 31 1 2).Closed :=
  checkCertificate_sound cert_chunk34 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk35 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) (E (J 63 D) D))) (E (J 65 D) (E (J 67 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) D) (E (J 109 D) (E (J 117 D) D))) (E (J 125 D) (E (J 135 D) D))) D) (E (J 183 D) (E (J 211 D) (E (J 213 D) D)))) D) D) (E (J 2939 D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 109 D) (E (J 117 D) D))) (E (J 125 D) (E (J 135 D) D))) D) (E (J 185 D) (E (J 213 D) D))) D) D) (E (J 3325 D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3341 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk35 : (State.power 77 96 29 2 2).Closed :=
  checkCertificate_sound cert_chunk35 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk36 : Certificate := (P (P (P (P (P (P (P (P D (E D (E (P D D) (E (P D D) D)))) (E (P (P D D) (E (J 49 D) (E (J 51 D) (E (J 51 D) D)))) (E (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (P (P D D) (E (J 51 D) D)) D)))) D) (E (P (P (P (P (P D (E (J 51 D) (E (J 53 D) (E (J 53 D) D)))) D) (E (J 57 D) (E (J 59 D) (E (J 59 D) D)))) (E (J 61 D) (E (J 63 D) (E (J 63 D) D)))) D) (E (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (J 59 D) (E (J 61 D) D))) (E (J 63 D) (E (J 65 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) D)))) D) D) (S (State.power 77 96 31 1 2) chunk34)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 61 D) (E (J 61 D) D)))) D) D) (E (J 69 D) (E (J 69 D) (E (J 69 D) D)))) D) D) (E (J 81 D) (E (J 85 D) (E (J 85 D) D)))) D) (E (J 97 D) (E (J 103 D) (E (J 103 D) D)))) (E (J 109 D) (E (J 117 D) (E (J 117 D) D)))) D) (E (J 151 D) (E (J 171 D) (E (J 171 D) (E (J 171 D) D))))) D) D) (E (J 671 D) (E (J 2077 D) (E (J 2227 D) (E (J 2231 D) D))))) (S (State.power 77 96 29 2 2) chunk35)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk36 : (State.search 77 96 29 3).Closed :=
  checkCertificate_sound cert_chunk36 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk37 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 109 D) (E (J 111 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 125 D) (E (J 129 D) D))) D) D) (E (J 153 D) (E (J 159 D) D))) (E (J 167 D) (E (J 175 D) D))) D) D) (E (J 245 D) (E (J 267 D) D))) D) D) (E (J 583 D) (E (J 785 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 611 D) (E (J 837 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 611 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk37 : (State.power 77 96 23 2 2).Closed :=
  checkCertificate_sound cert_chunk37 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk38 : Certificate := (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) (E (J 187 D) D))) D) D) D) D) D) D) (E (J 227 D) (E (J 231 D) D))) D) (E (J 245 D) (E (J 249 D) D))) (E (J 255 D) (E (J 261 D) D))) D) (E (J 281 D) (E (J 289 D) D))) (E (J 297 D) (E (J 305 D) D))) D) (E (J 337 D) (E (J 349 D) D))) D) D) D) (E (J 489 D) (E (J 521 D) D))) D) D) (E (J 805 D) (E (J 911 D) D))) D) (E (J 1565 D) (E (J 2079 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 169 D) D)) (E (J 171 D) D)) D) D) (E (J 183 D) D)) D) (E (J 191 D) D)) D) D) D) D) D) D) (E (J 233 D) D)) D) (E (J 253 D) D)) (E (J 265 D) D)) D) (E (J 293 D) D)) (E (J 309 D) D)) D) (E (J 353 D) D)) D) D) D) (E (J 525 D) D)) D) D) (E (J 905 D) D)) D) (E (J 1995 D) D)) D)) (E (J 75 (P (P (P (P (P (P (P D (E (J 527 D) D)) D) D) (E (J 911 D) D)) D) (E (J 2025 D) D)) D)) (E (J 75 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk38 : (State.power 77 96 19 2 2).Closed :=
  checkCertificate_sound cert_chunk38 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk39 : Certificate := (P (P (P (P (P (S (State.search 77 96 29 3) chunk36) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) (E (J 83 D) (E (J 83 D) D)))) D) D) (E (J 91 D) (E (J 93 D) (E (J 93 D) D)))) (E (J 93 D) (E (J 95 D) (E (J 95 D) D)))) D) (E (J 101 D) (E (J 105 D) (E (J 105 D) D)))) D) D) (E (J 119 D) (E (J 123 D) (E (J 123 D) D)))) (E (J 129 D) (E (J 133 D) (E (J 133 D) D)))) D) D) (E (J 169 D) (E (J 181 D) (E (J 181 D) D)))) D) D) (E (J 283 D) (E (J 323 D) (E (J 325 D) D)))) D) (E (J 629 D) (E (J 941 D) (E (J 953 D) D)))) (E (J 2073 D) D))) (S (State.power 77 96 23 2 2) chunk37))) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) (E (J 143 D) D))) D) (E (J 149 D) (E (J 151 D) D))) (E (J 153 D) (E (J 155 D) D))) D) (E (J 161 D) (E (J 163 D) D))) (E (J 167 D) (E (J 169 D) D))) D) (E (J 179 D) (E (J 181 D) D))) D) D) D) (E (J 213 D) (E (J 219 D) D))) D) D) (E (J 257 D) (E (J 267 D) (E (J 267 D) D)))) D) (E (J 305 D) (E (J 321 D) (E (J 321 D) D)))) D) D) (E (J 445 D) (E (J 487 D) (E (J 487 D) D)))) (E (J 537 D) (E (J 601 D) (E (J 601 D) D)))) D) (E (J 969 D) (E (J 1231 D) (E (J 1237 D) D)))) D) D)) (S (State.power 77 96 19 2 2) chunk38)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk39 : (State.search 77 96 19 3).Closed :=
  checkCertificate_sound cert_chunk39 _ (by decide +kernel)

end OddValuation17
