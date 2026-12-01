import OddValuation17.Certificate106

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk856 : Certificate := (E (J 15 (P (P (P (S (State.search 637 798 23 4) chunk853) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 263 D) D)) D) D) (E (J 289 D) D)) D) (E (J 311 D) D)) D) D) D) D) D) D) (E (J 445 D) D)) D) (E (J 521 D) D)) (E (J 571 D) D)) D) (E (J 719 D) D)) (E (J 833 D) D)) D) (E (J 1259 D) D)) D) D) D)) (E (J 117 D) (E (J 119 D) D)))) (E (J 191 D) (E (J 519 D) (E (J 577 D) D))))) (E (J 17 (P (P (P (P (P (P (S (State.search 8281 10431 31 4) chunk855) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) (E (J 161 D) D)) D) D) (E (J 233 D) D)) D) D) (E (J 523 D) D)) D)) D)) D) D) (E (J 69 (P (P (P (P D D) D) (E (J 1431 D) D)) (E (J 3145 D) D))) (E (J 79 D) D))) D) (E (J 179 D) (E (J 339 D) D)))) (E (J 17 (P (P (P (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) (E (J 71 D) D)) D) (E (J 193 D) D))) (E (J 17 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk856 : (State.power 49 57 13 1 4).Closed :=
  checkCertificate_sound cert_chunk856 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk857 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D D) (E (J 89 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk857 : (State.search 539 684 67 4).Closed :=
  checkCertificate_sound cert_chunk857 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk858 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 151 D) D)) D) D) (E (J 179 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk858 : (State.search 32879 42408 67 3).Closed :=
  checkCertificate_sound cert_chunk858 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk859 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 197 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk859 : (State.search 31801 41040 71 3).Closed :=
  checkCertificate_sound cert_chunk859 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk860 : Certificate := (P (P (P (P (P (S (State.search 31801 41040 71 3) chunk859) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 171 D) D)) D) (E (J 191 D) D)) D) D) (E (J 237 D) D)) (E (J 261 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 227 D) D)) D) (E (J 263 D) D)) D) D) (E (J 361 D) D)) (E (J 419 D) D)) D) (E (J 641 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk860 : (State.search 31801 41040 61 3).Closed :=
  checkCertificate_sound cert_chunk860 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk861 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 161 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 193 D) D)) D) (E (J 219 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk861 : (State.search 28567 36936 73 3).Closed :=
  checkCertificate_sound cert_chunk861 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk862 : Certificate := (P (P (P (P (S (State.search 28567 36936 73 3) chunk861) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 209 D) D)) D) (E (J 239 D) D)) D) D) (E (J 317 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 209 D) D)) D) D) (E (J 253 D) D)) D) (E (J 297 D) D)) D) D) (E (J 429 D) D)) (E (J 513 D) D)) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk862 : (State.search 28567 36936 65 3).Closed :=
  checkCertificate_sound cert_chunk862 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk863 : Certificate := (P (P (P (S (State.search 28567 36936 65 3) chunk862) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 175 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 235 D) D)) D) D) D) (E (J 301 D) D)) D) D) (E (J 397 D) D)) D) (E (J 523 D) D)) D) D) (E (J 1135 D) D)) (E (J 1997 D) D)) D)) D)) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 195 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 245 D) D)) D) (E (J 271 D) D)) D) D) D) (E (J 361 D) D)) D) D) (E (J 509 D) D)) D) (E (J 733 D) D)) D) D) (E (J 2987 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk863 : (State.search 28567 36936 59 3).Closed :=
  checkCertificate_sound cert_chunk863 _ (by decide +kernel)

end OddValuation17
